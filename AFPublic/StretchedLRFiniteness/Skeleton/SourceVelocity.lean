/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SingularColumn
import AFPublic.Shared.RingTheory.DivisorDerivation
import AFPublic.Shared.LinearAlgebra.RelationSection
import Mathlib.Tactic

/-!
# Lifting a linear family of determinant velocities

We choose absolute derivations on the fixed divisor field linearly
in the source velocity for the comparison in `local-theorem-1`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

open Classical in
/-- Each velocity lifting a projectively stationary determinant
admits a compatible derivation of the divisor field. We impose the
compatibility on all polynomials before choosing a linear section. -/
theorem exists_source_velocity [Algebra ℂ F] {E : Type} [AddCommGroup E] [Module ℂ E]
    (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F)
    (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c) (σ : E →ₗ[ℂ] CoordRep ℂ Q a) :
    let A := rightSchofieldMatrix τ U
    (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    (∀ v, ∃ c : ℂ, (A.adjugate * sourceExtensionBlock τ (σ v)).trace = c • A.det) →
    ∃ δ : E →ₗ[ℂ] Derivation ℤ F F, ∀ v, ∃ D : Derivation ℤ Poly Poly,
      A.map D = sourceExtensionBlock τ (σ v) ∧ (∀ x, δ v (φ x) = φ (D x)) ∧
        (∀ i, D (X i) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ, ∀ c, D (C c) = C (d c) := by
  intro A hker hφ ht
  refine LinearMap.exists_relation_section (k := ℂ)
    (fun (v : E) (δ : Derivation ℤ F F) ↦ ∃ D : Derivation ℤ Poly Poly,
      A.map D = sourceExtensionBlock τ (σ v) ∧ (∀ x, δ (φ x) = φ (D x)) ∧
        (∀ i, D (X i) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ, ∀ c, D (C c) = C (d c)) ?_ ?_ ?_ ?_
  · refine ⟨0, ?_, ?_, by simp, 0, by simp⟩
    · ext
      simp
    · simp
  · rintro x y u v ⟨D, hD, hu', hx, d, hd⟩ ⟨E', hE, hv', hy, e, he⟩
    refine ⟨D + E', ?_, fun z ↦ ?_, by simp [hx, hy], d + e, by simp [hd, he]⟩
    · rw [map_add, map_add, ← hD, ← hE]
      rfl
    · simp only [_root_.add_apply, map_add, hu', hv']
  · rintro c x u ⟨D, hD, hu', hx, d, hd⟩
    refine ⟨c • D, ?_, fun z ↦ ?_, by simp [hx], c • d, ?_⟩
    · rw [map_smul, map_smul, ← hD]
      rfl
    · rw [_root_.smul_apply, _root_.smul_apply, hu', smul_eq_C_mul, map_mul, hC,
        Algebra.smul_def]
    · intro a
      rw [_root_.smul_apply, hd, smul_eq_C_mul, _root_.smul_apply, smul_eq_mul, map_mul]
  · intro v
    obtain ⟨D, hD, hx, hc⟩ := exists_source_coefficient_derivation τ U (σ v) hu
    have hd : A.det ∣ D A.det := by
      obtain ⟨c, hc⟩ := ht v
      erw [Matrix.derivation_det D A, hD, hc, smul_eq_C_mul]
      exact dvd_mul_left _ _
    obtain ⟨δ, he⟩ := D.exists_on_divisor φ hker hφ hd
    exact ⟨δ, D, hD, he, hx, hc⟩

end StretchedLRFiniteness.Skeleton
