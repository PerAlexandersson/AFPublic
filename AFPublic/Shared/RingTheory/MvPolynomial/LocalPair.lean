/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.IndependentHeight
public import AFPublic.Shared.RingTheory.MvPolynomial.LocalVariation
public import Mathlib.RingTheory.RegularLocalRing.Defs
import AFPublic.Shared.RingTheory.PairCotangent
import AFPublic.Shared.RingTheory.PairLocalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic

/-!
# Local generation by two independent first variations

For the common base in `local-extension-blocks-and-residues`, identify
the localized pair ideal with the maximal ideal. In the polynomial ring
we retain an explicit denominator away from the evaluation prime.
-/

public section

open IsLocalRing

/-- Two classes independent modulo the prime square generate the prime
after localization if the ring is regular and the prime has height at most two. -/
theorem Ideal.map_eq_pair_of_independent {R : Type} [CommRing R] [IsRegularRing R]
    (P : Ideal R) [P.IsPrime] {f g : R} (hf : f ∈ P) (hg : g ∈ P) (hh : P.height ≤ 2)
    (hi : ∀ a b : R, a * f + b * g ∈ P ^ 2 → a ∈ P ∧ b ∈ P) :
    P.map (algebraMap R (Localization.AtPrime P)) =
      (Ideal.span {f, g}).map (algebraMap R (Localization.AtPrime P)) := by
  let S := Localization.AtPrime P
  let φ := algebraMap R S
  have hd : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) ≤ 2 := by
    have he := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp
      (inferInstance : IsRegularLocalRing S)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S] at he
    have hu := WithBot.coe_le_coe.mpr hh
    rw [← he] at hu
    exact_mod_cast hu
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal P S
  have h₁ : φ f ∈ maximalIdeal S := hm ▸ Ideal.mem_map_of_mem φ hf
  have h₂ : φ g ∈ maximalIdeal S := hm ▸ Ideal.mem_map_of_mem φ hg
  rw [hm, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  exact maximalIdeal_eq_span_pair_of_cotangent h₁ h₂ hd
    (Localization.AtPrime.pair_independent P hi)

namespace MvPolynomial

variable {K k σ ι : Type} [Field K] [Field k] [Algebra K k] [Fintype σ] [Fintype ι]

/-- At a point with all but two coordinates independent, a nonzero minor
of first derivatives tests local membership by ordinary evaluation. -/
theorem local_pair_iff (x y z : σ → k) {d : ι → σ}
    (hi : AlgebraicIndependent K (x ∘ d)) (hc : Fintype.card σ ≤ Fintype.card ι + 2)
    {f g : MvPolynomial σ K} (hf : aeval x f = 0) (hg : aeval x g = 0)
    (hm : (lineAt x y (map (algebraMap K k) f)).coeff 1 *
          (lineAt x z (map (algebraMap K k) g)).coeff 1 ≠
        (lineAt x z (map (algebraMap K k) f)).coeff 1 *
          (lineAt x y (map (algebraMap K k) g)).coeff 1)
    (q : MvPolynomial σ K) :
    aeval x q = 0 ↔ ∃ r : MvPolynomial σ K, aeval x r ≠ 0 ∧ r * q ∈ Ideal.span {f, g} := by
  let P := RingHom.ker (aeval (R := K) x).toRingHom
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have hh : P.height ≤ 2 := by
    simpa using! height_le_of_independent hi hc
  have he := Ideal.map_eq_pair_of_independent P (f := f) (g := g) hf hg hh
    (pair_independent_of_lineAt x y z hf hg hm)
  let S := Localization.AtPrime P
  change q ∈ P ↔ ∃ r ∈ P.primeCompl, r * q ∈ Ideal.span {f, g}
  rw [← IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S, ← he]
  exact ⟨Ideal.mem_map_of_mem _, fun h ↦ by
    obtain ⟨r, hr, hq⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S P q).mp h
    exact (hp.mem_or_mem hq).resolve_left hr⟩

end MvPolynomial
