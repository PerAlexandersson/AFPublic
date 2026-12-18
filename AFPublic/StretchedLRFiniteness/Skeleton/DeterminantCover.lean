/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourcePairing
public import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.RayLevel
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerKing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.RingTheory.Nullstellensatz
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Qualitative determinant covers -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- The degree-one determinant system for the specified source covers the
open of the original character at all primes. -/
@[expose] def CoversRay (τ : AIdx a b ≃ VIdx a b) (χ : Q.Vertex → ℤ) : Prop :=
  ∀ p : PrimeSpectrum (MvPolynomial (RepVar b) ℂ),
    p ∈ Moduli.rayOpen (k := ℂ) b χ ↔
      ∃ U : CoordRep ℂ Q.Vertex a, targetDeterminant τ U ∉ p.asIdeal

/-- After choosing one positive level, all positive multiples give covers.
The proof uses the entire semi-invariant space at each such multiple. -/
theorem exists_determinant_ray_level (a b : Q.Vertex → ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ l : ℕ, 0 < l → m ∣ l →
      ∀ τl : AIdx (l • a) b ≃ VIdx (l • a) b, CoversRay τl (eulerWeightLeft a) := by
  obtain ⟨m, hm, h⟩ := Moduli.exists_rayOpen_level (k := ℂ) b (eulerWeightLeft a)
  refine ⟨m, hm, fun l hl hml τl p => ?_⟩
  have hw : eulerWeightLeft (l • a) = l • eulerWeightLeft a := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, Reduction.coordLeftEulerWeight_nsmul]
    rfl
  rw [h l hl hml, ← hw, ← complete_target_span τl]
  constructor
  · rintro ⟨s, hs, hsp⟩
    by_contra! hn
    have hle : Submodule.span ℂ (Set.range fun U => targetDeterminant τl U) ≤
        p.asIdeal.restrictScalars ℂ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨U, rfl⟩
      exact hn U
    exact hsp (hle hs)
  · rintro ⟨U, hu⟩
    exact ⟨_, Submodule.subset_span ⟨U, rfl⟩, hu⟩

/-- The level and an actual square indexing for a reduced pair. -/
theorem exists_determinant_ray_cover (hp : Pair.IsReduced ⟨Q, a, b⟩) :
    ∃ (m : ℕ) (_ : 0 < m) (τ : AIdx (m • a) b ≃ VIdx (m • a) b),
      CoversRay τ (eulerWeightLeft a) := by
  obtain ⟨m, hm, h⟩ := exists_determinant_ray_level a b
  obtain ⟨τ⟩ := Reduction.exists_schofieldIndex_nsmul hp.1.1.1 m
  exact ⟨m, hm, τ, h m hm dvd_rfl τ⟩

open Classical in
/-- The extra generic charts lie in the union of the fixed-source charts.
Interpolation works for an arbitrary ideal of the two-source ring. -/
theorem genericSourceMatrix_det_mem_of_charts (τ : AIdx a b ≃ VIdx a b)
    (J : Ideal (TwoSourceRing a b)) (h : ∀ U, genericChartValue τ U ∈ J)
    (ι : RepVar a → RepVar a ⊕ RepVar a) : (genericSourceMatrix τ ι).det ∈ J := by
  let φ : MvPolynomial (RepVar b) ℂ →+* TwoSourceRing a b := genericOuter.comp C
  have he (y : RepVar a → ℂ) :
      eval (fun i => algebraMap ℂ (MvPolynomial (RepVar b) ℂ) (y i)) (sourceEquation τ) ∈
        (J.comap φ).restrictScalars ℂ := by
    let U : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm y
    have hU : arrowCoords a a ℂ U = y := LinearEquiv.apply_symm_apply _ _
    have hu := h U
    rw [genericChartValue, ← eval_sourceEquation τ U, hU] at hu
    exact hu
  have hd := Spanning.coeff_mem_of_forall_eval_mem (sourceEquation τ) _ he
  rw [genericSourceMatrix_det, (sourceEquation τ).as_sum, map_sum, map_sum]
  apply Ideal.sum_mem
  intro d _
  rw [monomial_eq, map_mul, rename_C, map_mul]
  exact J.mul_mem_right _ (hd d)

open Classical in
/-- Over the two-source field, the chart collection used for descent covers
exactly the inverse image of the ray open, including at nonclosed primes. -/
theorem CoversRay.comap_iff (τ : AIdx a b ≃ VIdx a b) {χ : Q.Vertex → ℤ}
    (hc : CoversRay τ χ) (p : PrimeSpectrum (TwoSourceRing a b)) :
    PrimeSpectrum.comap (genericOuter.comp C) p ∈ Moduli.rayOpen (k := ℂ) b χ ↔
      (genericSourceMatrix τ Sum.inl).det ∉ p.asIdeal ∨
      (genericSourceMatrix τ Sum.inr).det ∉ p.asIdeal ∨
      ∃ U, targetDeterminant τ U ≠ 0 ∧ genericChartValue τ U ∉ p.asIdeal := by
  rw [hc]
  change (∃ U, genericChartValue τ U ∉ p.asIdeal) ↔ _
  constructor
  · rintro ⟨U, hu⟩
    refine Or.inr (Or.inr ⟨U, ?_, hu⟩)
    intro he
    exact hu (by rw [genericChartValue, he, map_zero, map_zero]; exact p.asIdeal.zero_mem)
  · intro h
    by_contra! hn
    have hd := genericSourceMatrix_det_mem_of_charts τ p.asIdeal hn
    rcases h with h | h | ⟨U, _, h⟩
    · exact h (hd Sum.inl)
    · exact h (hd Sum.inr)
    · exact h (hn U)

/-- The ray open on complex points is the full numerical semistable locus.
The index equivalence records total balance. -/
theorem mem_eulerRay_iff_semistable (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep ℂ Q.Vertex b) :
    Moduli.coordinatePoint (arrowCoords b b ℂ B) ∈
      Moduli.rayOpen (k := ℂ) b (eulerWeightLeft a) ↔ IsSemistable (eulerWeightLeft a) B := by
  apply Moduli.coordinatePoint_mem_rayOpen_iff_semistable
    (Reduction.characterKingNonvanishing_leftEulerWeight a b)
  rw [Reduction.weight_leftEulerWeight]
  exact Reduction.eulerForm_eq_zero_of_schofieldIndex τ

/-- At every level exceeding the sum of maximal vertex Grassmannian
dimensions the fixed-source determinants cover the ray at all primes. -/
theorem coversRay_of_large_level
    (m : ℕ) (hm : ∑ i, b i ^ 2 / 4 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    CoversRay τm (eulerWeightLeft a) := by
  classical
  intro p
  rw [Moduli.mem_rayOpen_iff]
  constructor
  · rintro ⟨n, hn, s, hs, hsp⟩
    by_contra! h
    apply hsp
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p.asIdeal]
    intro x hx
    by_contra hv
    let B : CoordRep ℂ Q.Vertex b := (arrowCoords b b ℂ).symm x
    have hB : arrowCoords b b ℂ B = x := LinearEquiv.apply_symm_apply _ _
    have hr : Reduction.CharacterNonvanishing b (eulerWeightLeft a) B :=
      ⟨n, hn, s, hs, by rw [hB]; exact hv⟩
    obtain ⟨hss, hw⟩ :=
      Reduction.semistable_and_balanced_of_characterNonvanishing _ _ _ hr
    obtain ⟨U, hU⟩ :=
      Reduction.exists_homSpace_bot_of_semistable_euler a B hss hw m hm
    apply (schofieldDet_ne_zero_iff τm U B).mpr hU
    rw [← Reduction.eval_schofieldPolyRight, hB]
    exact hx _ (h U)
  · rintro ⟨U, hu⟩
    refine ⟨m, (Nat.zero_le _).trans_lt hm, targetDeterminant τm U, ?_, hu⟩
    have hw : eulerWeightLeft (m • a) = m • eulerWeightLeft a := by
      rw [eulerWeightLeft_eq_coordLeftEulerWeight, Reduction.coordLeftEulerWeight_nsmul]
      rfl
    rw [← hw, ← complete_target_span τm]
    exact Submodule.subset_span ⟨U, rfl⟩

end StretchedLRFiniteness.Skeleton
