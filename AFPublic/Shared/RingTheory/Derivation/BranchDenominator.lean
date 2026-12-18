/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.NormalizationDescent
import AFPublic.Shared.RingTheory.Derivation.PairDescent

/-! # Descending a denominator at a branch of the normalized hypersurface -/

public section

namespace ParameterCurve

variable {B T K F : Type} [Field B] [Field T] [Field K] [Field F]
  [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
  [Algebra B T] [Algebra T K] [Algebra T F] [IsScalarTower B T K] [IsScalarTower T K F]
  [CharZero B] [CharZero T] [IsAlgClosed K]

/-- If the ratio is defined over the smaller field of coefficients, descend
a regular expression without moving its denominator into the branch prime. -/
theorem branch_denominator {L : IntermediateField B F} (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hX : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F]
    (x : F) (hx : ∀ τ : F ≃+* F, (∀ a : T, τ (algebraMap T F a) = algebraMap T F a) →
      (∀ z ∈ L, τ z = z) → τ x = x) (J : Submodule K F)
    (a : F) (ha : IsIntegral (Algebra.adjoin K X) a)
    (hb : IsIntegral (Algebra.adjoin K X) (a * x)) (hj : a ∉ J) :
    let V := Submodule.span T {z : F | z ∈ L ∧ IsIntegral (Algebra.adjoin K X) z}
    ∃ d ∈ V, d ∉ J ∧ d * x ∈ V := by
  intro V
  have he : Submodule.span K (V : Set F) =
      ((integralClosure (Algebra.adjoin K X) F).restrictScalars K).toSubmodule := by
    unfold V
    rw [Submodule.span_span_of_tower, Subalgebra.normalization_descent hd ht hX]
  refine V.pair_descent J x ?_ a (he.symm ▸ ha) (he.symm ▸ hb) hj
  intro σ
  obtain ⟨τ, hτ, hL⟩ := hd.extend_automorphism ht (σ.restrictScalars B)
  have hc (b : T) : τ (algebraMap T F b) = algebraMap T F b := by
    rw [IsScalarTower.algebraMap_apply T K F, hτ]
    exact congrArg (algebraMap K F) (σ.commutes b)
  refine ⟨τ, hτ, ?_, hx τ hc hL⟩
  intro z hz
  change z ∈ Submodule.span T _ at hz
  induction hz using Submodule.span_induction with
  | mem z h => exact hL _ h.1
  | zero => exact map_zero τ
  | add z w _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | smul b z _ h => rw [Algebra.smul_def, map_mul, hc, h]

end ParameterCurve
