/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.FlatRelPrime

/-!
# Height of support primes of a two-equation quotient

A minimal prime over the annihilator of an element of a two-equation quotient
cannot contain a regular sequence of length three after localization.
-/

open scoped Pointwise

open RingTheory.Sequence

private theorem pair_quotient_depth_pos {R : Type} [CommRing R] [IsLocalRing R]
    (f g : R) (hreg : IsWeaklyRegular R [f, g])
    (hd : 3 ≤ IsLocalRing.depth (ModuleCat.of R R)) :
    1 ≤ IsLocalRing.depth (ModuleCat.of R (R ⧸ Ideal.span {f, g})) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hreg
  let N := ModuleCat.of R (Shrink.{0} (R ⧸ IsLocalRing.maximalIdeal R))
  have drop (M : Type) [AddCommGroup M] [Module R M] (a : R) (ha : IsSMulRegular M a) :
      IsLocalRing.depth (ModuleCat.of R M) - 1 ≤
        IsLocalRing.depth (ModuleCat.of R (QuotSMulTop a M)) := by
    let S := (ModuleCat.of R M).smulShortComplex a
    have hS : S.ShortExact := ha.smulShortComplex_shortExact
    have h := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right N S hS
    change IsLocalRing.depth (ModuleCat.of R M) ⊓
      (IsLocalRing.depth (ModuleCat.of R M) - 1) ≤ _ at h
    rwa [inf_eq_right.mpr tsub_le_self] at h
  have h₁ : 2 ≤ IsLocalRing.depth (ModuleCat.of R (QuotSMulTop f R)) :=
    (show (2 : ℕ∞) ≤ 3 - 1 by decide).trans
      ((tsub_le_tsub_right hd 1).trans (drop R f hreg.1))
  have h₂ : 1 ≤ IsLocalRing.depth (ModuleCat.of R (QuotSMulTop g (QuotSMulTop f R))) :=
    (show (1 : ℕ∞) ≤ 2 - 1 by decide).trans
      ((tsub_le_tsub_right h₁ 1).trans (drop (QuotSMulTop f R) g hreg.2))
  have hpair : Ideal.span {f, g} = (Ideal.ofList [f, g] • (⊤ : Ideal R)) := by
    rw [smul_eq_mul, Ideal.mul_top]
    congr 1
    ext x
    simp
  let e := (Submodule.quotEquivOfEq _ _ hpair).trans
    ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R f [g]).trans
      (Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul])))
  rw [IsLocalRing.depth_eq_of_linearEquiv e]
  exact h₂

namespace Ideal

/-- If height greater than two supplies a weakly regular sequence of length at least
three in the localized maximal ideal, a minimal prime over a pair colon has height
at most two. The pair is assumed to be weakly regular in the original ring. -/
public theorem height_le_two_of_mem_minimalPrimes_pair_colon_of_regular_sequences
    {R : Type} [CommRing R] [IsNoetherianRing R] {f g a : R}
    {P : Ideal R} [P.IsPrime]
    (hp : P ∈ ((Ideal.span {f, g} : Ideal R).colon {a}).minimalPrimes)
    (hpair : IsWeaklyRegular R [f, g])
    (hseq : 2 < P.height → ∃ rs : List (Localization.AtPrime P),
      3 ≤ rs.length ∧ IsWeaklyRegular (Localization.AtPrime P) rs ∧
      ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)) : P.height ≤ 2 := by
  by_contra! hheight
  obtain ⟨b, hb⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hp
  let S := Localization.AtPrime P
  let φ := algebraMap R S
  let J := Ideal.span {φ f, φ g}
  let m := IsLocalRing.maximalIdeal S
  have hJ : (Ideal.span {f, g}).map φ = J := by
    rw [Ideal.map_span, Set.image_pair]
  have hb₀ : φ b ∉ J := by
    rw [← hJ]
    intro hb'
    obtain ⟨r, hr, hmul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      P.primeCompl S (Ideal.span {f, g}) b).mp hb'
    apply hr
    rw [hb]
    exact Submodule.mem_colon_singleton.mpr hmul
  let w := Ideal.Quotient.mk J (φ b)
  have hw : w ≠ 0 := fun h ↦ hb₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmw : m ≤ LinearMap.ker (LinearMap.toSpanSingleton S (S ⧸ J) w) := by
    rw [show m = P.map φ from Localization.AtPrime.map_eq_maximalIdeal.symm,
      Ideal.map_le_iff_le_comap]
    intro r hr
    have hr' : r * b ∈ Ideal.span {f, g} := Submodule.mem_colon_singleton.mp (hb ▸ hr)
    have hmul : φ (r * b) ∈ J := hJ ▸ Ideal.mem_map_of_mem φ hr'
    change Ideal.Quotient.mk J (φ r) * Ideal.Quotient.mk J (φ b) = 0
    rw [← map_mul, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmul
  let F := Submodule.liftQ m (LinearMap.toSpanSingleton S (S ⧸ J) w) hmw
  have hF : F ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (m.mkQ 1)
    exact hw (by
      simpa only [F, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.toSpanSingleton_apply_one, LinearMap.zero_apply] using he)
  let e := Shrink.linearEquiv S (S ⧸ m)
  have hF' : F.comp e.toLinearMap ≠ 0 := fun h ↦
    hF (LinearMap.ext fun x ↦ by simpa using DFunLike.congr_fun h (e.symm x))
  have hz : IsLocalRing.depth (ModuleCat.of S (S ⧸ J)) = 0 :=
    (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).mpr (nontrivial_of_ne _ _ hF')
  obtain ⟨rs, hlen, hrs, hmem⟩ := hseq hheight
  have hreg : IsRegular S rs := IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal S hmem hrs
  have hd : 3 ≤ IsLocalRing.depth (ModuleCat.of S S) := by
    rw [IsLocalRing.depth_eq_sSup_length_isRegular]
    exact (show (3 : ℕ∞) ≤ rs.length from Nat.cast_le.mpr hlen).trans
      (le_sSup ⟨rs, hreg, hmem, rfl⟩)
  have hpair' : IsWeaklyRegular S [φ f, φ g] := by
    simpa only [List.map_cons, List.map_nil] using hpair.of_flat (S := S)
  have hpos := pair_quotient_depth_pos (φ f) (φ g) hpair' hd
  change 1 ≤ IsLocalRing.depth (ModuleCat.of S (S ⧸ J)) at hpos
  simp [hz] at hpos

/-- In a Noetherian unique factorization domain, relative primeness and a nonzero
first equation give the weak regularity needed for the pair-colon height bound. -/
public theorem height_le_two_of_mem_minimalPrimes_coprime_pair_colon_of_regular_sequences
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    {f g a : R} {P : Ideal R} [P.IsPrime]
    (hp : P ∈ ((Ideal.span {f, g} : Ideal R).colon {a}).minimalPrimes)
    (hf : f ≠ 0) (hfg : IsRelPrime f g)
    (hseq : 2 < P.height → ∃ rs : List (Localization.AtPrime P),
      3 ≤ rs.length ∧ IsWeaklyRegular (Localization.AtPrime P) rs ∧
      ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)) : P.height ≤ 2 :=
  height_le_two_of_mem_minimalPrimes_pair_colon_of_regular_sequences hp
    (hfg.weaklyRegular_pair hf) hseq

end Ideal
