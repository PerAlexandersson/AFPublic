/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The gauge character of an adjugate lift numerator -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
/-- The lift transforms with an Euler character power under the square gauge changes. -/
@[expose] def IsTwistedLift (τ : AIdx a b ≃ VIdx a b) (n : ℕ)
    (V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop :=
  ∀ g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ),
    ∃ L P : Matrix (AIdx a b) (AIdx a b) ℂ,
      L.det * P.det = χ_right a g ∧
      (∀ (U : CoordRep ℂ Q a) (W : CoordRep ℂ Q b),
        (diffMatrix U (g • W)).submatrix id τ = L * (diffMatrix U W).submatrix id τ * P) ∧
      (∀ p q : ℂ, (∀ i x, g i (g i x) = p • g i x - q • x) →
        L * L = p • L - q • 1) ∧
      (∀ p q : ℂ, (∀ i x, g⁻¹ i (g⁻¹ i x) = p • g⁻¹ i x - q • x) →
        P * P = p • P - q • 1) ∧
      ∀ W : CoordRep ℂ Q b,
        V.map (eval (arrowCoords b b ℂ (g • W))) * L =
          χ_right a g ^ n • (L * V.map (eval (arrowCoords b b ℂ W)))

private theorem adjugate_twist {I : Type} [Fintype I] [DecidableEq I]
    (A V V' L P : Matrix I I ℂ) (c : ℂ) (h : V' * L = c • (L * V)) :
    P * ((L * A * P).adjugate * V') * L =
      (L.det * P.det * c) • (A.adjugate * V) := by
  calc
    _ = (P * P.adjugate) * A.adjugate * L.adjugate * (V' * L) := by
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
      simp only [Matrix.mul_assoc]
    _ = c • ((P * P.adjugate) * A.adjugate * (L.adjugate * L) * V) := by
      rw [h, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul]
      ac_rfl

open Classical in
/-- Multiplication by the polynomial adjugate raises the lift character by one power. -/
theorem IsTwistedLift.numerator {τ : AIdx a b ≃ VIdx a b} {n : ℕ}
    {V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)}
    (hv : IsTwistedLift τ n V) (U : CoordRep ℂ Q a) :
    IsLiftNumerator a (n + 1) ((rightSchofieldMatrix τ U).adjugate * V) := by
  intro g
  obtain ⟨L, P, hd, he, hL, hP, hV⟩ := hv g
  refine ⟨P, L, hP, hL, ?_⟩
  intro W
  have hm (Y : CoordRep ℂ Q b) :
      ((rightSchofieldMatrix τ U).adjugate * V).map (eval (arrowCoords b b ℂ Y)) =
        ((diffMatrix U Y).submatrix id τ).adjugate * V.map (eval (arrowCoords b b ℂ Y)) := by
    let ε := eval (arrowCoords b b ℂ Y)
    have ha : (rightSchofieldMatrix τ U).adjugate.map ε =
        ((rightSchofieldMatrix τ U).map ε).adjugate := ε.map_adjugate _
    change ((rightSchofieldMatrix τ U).adjugate * V).map ε =
      ((diffMatrix U Y).submatrix id τ).adjugate * V.map ε
    rw [Matrix.map_mul, ha]
    unfold ε
    rw [eval_rightSchofieldMatrix]
  rw [hm, hm, he U W, adjugate_twist _ _ _ _ _ _ (hV W), hd, pow_succ,
    mul_comm (χ_right a g) (χ_right a g ^ n)]

end Quiver.RepSpace
