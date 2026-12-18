/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ColumnPlaces
public import AFPublic.StretchedLRFiniteness.Skeleton.ColumnConductor
public import AFPublic.Shared.RingTheory.Derivation.LogClass
import AFPublic.Shared.LinearAlgebra.Matrix.ColumnAdjustment
import Mathlib.Tactic

/-!
# The scalar class of a moving column

In `local-theorem-1` the local generators give logarithmic derivatives
of rational functions. A zero class yields a single adjustment over
the divisor field and hence a trivial column variation.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

open Classical in
/-- It suffices to test the logarithmic derivatives for one nonzero
column, with any fixed family of primitive scalings. -/
theorem trivialColumn_of_log [Algebra ℂ F] (τ : AIdx a b ≃ VIdx a b)
    (U ξ : CoordRep ℂ Q a) (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (φ : Poly →+* F) (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c)
    (D : Derivation ℤ Poly Poly) (δ : Derivation ℤ F F)
    (he : ∀ a, δ (φ a) = φ (D a)) :
    let A := rightSchofieldMatrix τ U
    let J := sourceExtensionBlock τ ξ
    let B := (A.map φ).adjugate
    Irreducible A.det → (∃ c : ℂ, (A.adjugate * J).trace = c • A.det) →
    (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    A.map D = J → ∀ j, (fun i ↦ B i j) ≠ 0 →
    ∀ c : ColumnPlace a φ A.det → F, ColumnPlace.Primitive (fun i ↦ B i j) c →
    Derivation.logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c δ = 0 →
    TrivialColumn a φ A J := by
  intro A J B hf ht hker hφ hD j hj c hc hzero
  obtain ⟨t, hreg⟩ := (Derivation.logClass_eq_zero_iff ℂ _ _ c δ).mp hzero
  have hd : A.det ∣ D A.det := by
    obtain ⟨u, h⟩ := ht
    erw [Matrix.derivation_det D A, hD, h, smul_eq_C_mul]
    exact dvd_mul_left _ _
  let M := Matrix.adjugateJet (A.map φ) (J.map φ)
  have hM : (A.adjugate.map D).map φ = M := by
    erw [Matrix.map_derivation_adjugate D A φ, hD]
  have hjet (i) : δ (B i j) = M i j := by
    rw [← hM, ← show A.adjugate.map φ = B from φ.map_adjugate _]
    exact he _
  apply TrivialColumn.of_integral τ U ξ hu φ hf ht hker hφ
  intro w v l m _ _ hB hv
  obtain ⟨s, u, hs, hsw, hsv⟩ := Matrix.column_adjustment B M w v l m hB hv j hj t
  refine ⟨u, ?_⟩
  intro P hp hh ha ho R hR
  let p : ColumnPlace a φ A.det := ⟨P, hp, hh, ha, ho, R, hR⟩
  obtain ⟨h₀, hi, r, hr, hsum⟩ := hc p
  obtain ⟨_, _, hδ⟩ := normalized_source_derivation τ U hu φ D δ he hf hker hφ hd
    P hp hh ha ho R hR
  have hw (i) : ((c p * s) • w) i = c p * B i j := by
    rw [hsw, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨c p * s, mul_ne_zero h₀ hs, fun i ↦ by rw [hw]; exact hi i, ?_,
    r, hr, by simp_rw [hw]; exact hsum⟩
  intro i
  have h := (hδ _ (hi i)).sub ((hreg p).mul (hi i))
  have heq : ((c p * s) • (v + u • w)) i =
      δ (c p * B i j) - (δ (c p) / c p - t) * (c p * B i j) := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc]
    rw [← hsv, δ.leibniz, hjet, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [heq]
  exact h

end StretchedLRFiniteness.Skeleton
