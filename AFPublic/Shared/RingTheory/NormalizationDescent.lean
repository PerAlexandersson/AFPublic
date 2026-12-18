/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.ConductorDescent
public import AFPublic.Shared.RingTheory.AffineConductor
public import Mathlib.RingTheory.Derivation.Basic

/-! # Descent of normalization by conjugating the constants -/

public section

namespace Subalgebra

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F]
  [CharZero k] [IsAlgClosed K]

/-- Every element of the normalization is a linear combination of elements
of the normalization in the original function field. A conductor element
over that field first puts the entire normalization in the extended span. -/
theorem normalization_descent {L : IntermediateField k F} (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hx : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F] :
    let R := Algebra.adjoin K X
    ((integralClosure R F).restrictScalars K).toSubmodule =
      Submodule.span K {x : F | x ∈ L ∧ IsIntegral R x} := by
  intro R
  let S := (integralClosure R F).restrictScalars K
  obtain ⟨d, hl, hn, h⟩ := conductor_descent hd ht hx (affine_conductor R)
  have hp : S.toSubmodule ≤ Submodule.span K (L : Set F) := by
    rw [span_field_eq_adjoin]
    intro x hxi
    have hm : d * x ∈ Algebra.adjoin K (L : Set F) := Algebra.adjoin_mono hx (h x hxi)
    have hi : d⁻¹ ∈ Algebra.adjoin K (L : Set F) := Algebra.subset_adjoin (L.inv_mem hl)
    have he := (Algebra.adjoin K (L : Set F)).mul_mem hi hm
    rwa [inv_mul_cancel_left₀ hn] at he
  apply Submodule.scalar_descent (IsAlgClosed.fixed_scalars (k := k))
    L.toSubalgebra.toSubmodule S.toSubmodule hp
  intro σ
  obtain ⟨τ, hτ, hL⟩ := hd.extend_automorphism ht σ
  exact ⟨τ, hτ, hL, stable_normalization R τ
    (stable_generators σ τ hτ fun z hz ↦ hL z (hx hz))⟩

/-- Coefficient derivations preserve every integral element of the affine model. -/
theorem normalization_derivation {L : IntermediateField k F} (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hx : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F]
    (D : Derivation ℤ F F) (δ : Derivation ℤ K K)
    (he : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a))
    (hz : ∀ z ∈ L, D z = 0) (x : F) (h : IsIntegral (Algebra.adjoin K X) x) :
    IsIntegral (Algebra.adjoin K X) (D x) := by
  let S := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
  have hm : x ∈ Submodule.span K {z : F | z ∈ L ∧ IsIntegral (Algebra.adjoin K X) z} := by
    rw [← normalization_descent hd ht hx]
    exact h
  change D x ∈ S
  clear h
  induction hm using Submodule.span_induction with
  | mem z h => rw [hz z h.1]; exact S.zero_mem
  | zero => rw [map_zero]; exact S.zero_mem
  | add z w _ _ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
  | smul a z h h' =>
    rw [← normalization_descent hd ht hx] at h
    rw [Algebra.smul_def, D.leibniz, he, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem (S.algebraMap_mem _) h') (S.mul_mem h (S.algebraMap_mem _))

end Subalgebra
