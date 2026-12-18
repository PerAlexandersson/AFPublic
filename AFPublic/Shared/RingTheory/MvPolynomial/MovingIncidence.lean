/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.IncidenceFiber
public import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Tactic

/-! # Incidence after making the two source blocks generic -/

public section

noncomputable section

namespace MvPolynomial

open scoped nonZeroDivisors

variable {R S σ τ k : Type*} [CommRing R] [CommRing S] [Field k]

/-- Clearing powers of one element commutes with arbitrary localization. -/
theorem mem_map_iff_exists_pow_mul [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    {I J : Ideal R} {a : R} (h : ∀ x, x ∈ J ↔ ∃ n : ℕ, a ^ n * x ∈ I) (y : S) :
    y ∈ J.map (algebraMap R S) ↔
      ∃ n : ℕ, algebraMap R S a ^ n * y ∈ I.map (algebraMap R S) := by
  obtain ⟨x, d, rfl⟩ := IsLocalization.exists_mk'_eq M y
  rw [IsLocalization.mk'_mem_map_algebraMap_iff M]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨n, hn⟩ := (h _).mp hx
    refine ⟨n, ?_⟩
    rw [← map_pow, ← IsLocalization.mk'_one (M := M), ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff M]
    exact ⟨s, hs, by rwa [mul_left_comm]⟩
  · rintro ⟨n, hn⟩
    rw [← map_pow, ← IsLocalization.mk'_one (M := M), ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff M] at hn
    obtain ⟨s, hs, hx⟩ := hn
    exact ⟨s, hs, (h _).mpr ⟨n, by rwa [mul_left_comm]⟩⟩

/-- The generic source map is a localization, with the coefficient and
variable blocks interchanged before applying the fraction field map. -/
theorem genericOuter_isLocalization :
    letI := (genericOuter (k := k) (σ := σ) (τ := τ)).toAlgebra
    ∃ M : Submonoid (MvPolynomial σ (MvPolynomial τ k)),
      IsLocalization M (MvPolynomial τ (FractionRing (MvPolynomial σ k))) := by
  let e := (((sumAlgEquiv k σ τ).symm.trans (renameEquiv k (Equiv.sumComm σ τ))).trans
    (sumAlgEquiv k τ σ)).toRingEquiv
  let M := (MvPolynomial σ k)⁰.map (C (σ := τ))
  let := algebraMvPolynomial (σ := τ) (R := MvPolynomial σ k)
    (S := FractionRing (MvPolynomial σ k))
  exact ⟨M.map e.symm, IsLocalization.isLocalization_of_base_ringEquiv M
    (MvPolynomial τ (FractionRing (MvPolynomial σ k))) e.symm⟩

variable [IsDomain R]

/-- Contraction of the two equations from the generic target. -/
def movingIncidence (f : MvPolynomial σ R) : Ideal (MvPolynomial (σ ⊕ σ) R) :=
  let φ := algebraMap R (FractionRing R)
  (incidenceIdeal (map φ f) (map φ f)).comap (map φ)

/-- This contraction agrees with contraction from any chart obtained
by inverting one nonzero evaluation. -/
theorem movingIncidence_eq_comap [Algebra R S] (f : MvPolynomial σ R)
    (p : σ → R) (a : R) (ha : a ≠ 0) (he : eval p f = a) [IsLocalization.Away a S] :
    let G := map (algebraMap R S) f
    movingIncidence f = (incidenceIdeal G G).comap (map (algebraMap R S)) := by
  obtain ⟨φ, hφ, h⟩ := incidenceIdeal_away_comap (S := S) (K := FractionRing R)
    (L := FractionRing R) f p a ha he
  intro G
  unfold G
  rw [← h, Ideal.comap_comap]
  have hc : (map (σ := σ ⊕ σ) φ).comp (map (algebraMap R S)) =
      map (algebraMap R (FractionRing R)) := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    simp only [RingHom.comp_apply, map_map, hφ]
    simp
  rw [hc]
  simp [movingIncidence, MvPolynomial.map_id]

/-- All principal charts given by nonzero evaluations determine the same
ideal. The exponent clearing a denominator may depend on the chart. -/
theorem mem_movingIncidence_iff (f : MvPolynomial σ R) (p : σ → R)
    (a : R) (ha : a ≠ 0) (he : eval p f = a) (x : MvPolynomial (σ ⊕ σ) R) :
    x ∈ movingIncidence f ↔ ∃ n : ℕ, C a ^ n * x ∈ incidenceIdeal f f := by
  let S := Localization.Away a
  let _ := algebraMvPolynomial (σ := σ ⊕ σ) (R := R) (S := S)
  rw [movingIncidence_eq_comap (S := S) f p a ha he, Ideal.mem_comap,
    ← incidenceIdeal_map]
  change algebraMap _ (MvPolynomial (σ ⊕ σ) S) x ∈
    (incidenceIdeal f f).map (algebraMap _ (MvPolynomial (σ ⊕ σ) S)) ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff ((Submonoid.powers a).map C)]
  constructor
  · rintro ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, h⟩
    exact ⟨n, by rwa [map_pow] at h⟩
  · rintro ⟨n, h⟩
    exact ⟨C (a ^ n), ⟨a ^ n, ⟨n, rfl⟩, rfl⟩, by rwa [map_pow]⟩

/-- The ideal of the moving incidence after making the outer variables generic. -/
def genericIncidence (f : MvPolynomial σ (MvPolynomial τ k)) :
    Ideal (MvPolynomial τ (FractionRing (MvPolynomial (σ ⊕ σ) k))) :=
  (movingIncidence f).map genericOuter

/-- The same clearing criterion after passage to the two-source function field. -/
theorem mem_genericIncidence_iff (f : MvPolynomial σ (MvPolynomial τ k))
    (p : σ → MvPolynomial τ k) (a : MvPolynomial τ k) (ha : a ≠ 0) (he : eval p f = a)
    (y : MvPolynomial τ (FractionRing (MvPolynomial (σ ⊕ σ) k))) :
    y ∈ genericIncidence f ↔ ∃ n : ℕ, genericOuter (C a) ^ n * y ∈
      Ideal.span {genericOuter (rename Sum.inl f), genericOuter (rename Sum.inr f)} := by
  let _ := (genericOuter (k := k) (σ := σ ⊕ σ) (τ := τ)).toAlgebra
  obtain ⟨M, hM⟩ := genericOuter_isLocalization (k := k) (σ := σ ⊕ σ) (τ := τ)
  have h := mem_map_iff_exists_pow_mul M (mem_movingIncidence_iff f p a ha he) y
  simpa only [genericIncidence, RingHom.algebraMap_toAlgebra, incidenceIdeal, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton] using h

/-- Source localization preserves reducedness, including the empty chart. -/
theorem genericIncidence_isRadical {f : MvPolynomial σ (MvPolynomial τ k)}
    (h : (movingIncidence f).IsRadical) : (genericIncidence f).IsRadical := by
  let _ := (genericOuter (k := k) (σ := σ ⊕ σ) (τ := τ)).toAlgebra
  obtain ⟨M, hM⟩ := genericOuter_isLocalization (k := k) (σ := σ ⊕ σ) (τ := τ)
  exact Ideal.radical_eq_iff.mp <| (IsLocalization.map_radical M _ (movingIncidence f)).symm.trans
    (congrArg (Ideal.map genericOuter) h.radical)

/-- The localization of an integral incidence is integral if nonempty. -/
theorem genericIncidence_isPrime {f : MvPolynomial σ (MvPolynomial τ k)}
    (h : (movingIncidence f).IsPrime) (hne : genericIncidence f ≠ ⊤) :
    (genericIncidence f).IsPrime := by
  let _ := (genericOuter (k := k) (σ := σ ⊕ σ) (τ := τ)).toAlgebra
  obtain ⟨M, hM⟩ := genericOuter_isLocalization (k := k) (σ := σ ⊕ σ) (τ := τ)
  exact IsLocalization.isPrime_of_isPrime_disjoint M _ _ h
    ((IsLocalization.map_algebraMap_ne_top_iff_disjoint M _ _).mp hne)

/-- Every component after source localization still dominates the target.
A nonzero target polynomial becomes a unit before the first contraction. -/
theorem genericOuter_C_notMem_minimalPrime (f : MvPolynomial σ (MvPolynomial τ k))
    {P : Ideal (MvPolynomial τ (FractionRing (MvPolynomial (σ ⊕ σ) k)))}
    (hp : P ∈ (genericIncidence f).minimalPrimes) {d : MvPolynomial τ k} (hd : d ≠ 0) :
    genericOuter (C d) ∉ P := by
  let _ := (genericOuter (k := k) (σ := σ ⊕ σ) (τ := τ)).toAlgebra
  obtain ⟨M, hM⟩ := genericOuter_isLocalization (k := k) (σ := σ ⊕ σ) (τ := τ)
  have hc : P.comap genericOuter ∈ (movingIncidence f).minimalPrimes := by
    exact (Set.ext_iff.mp (IsLocalization.minimalPrimes_map M
      (MvPolynomial τ (FractionRing (MvPolynomial (σ ⊕ σ) k))) (movingIncidence f)) P).mp hp
  let φ := algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))
  obtain ⟨Q, hQ, _, he⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (map φ) _ hc
  change C d ∉ P.comap genericOuter
  rw [← he, Ideal.mem_comap, map_C]
  refine fun hx ↦ hQ.ne_top (Q.eq_top_of_isUnit_mem hx ?_)
  exact (((map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr hd).isUnit).map C

end MvPolynomial
