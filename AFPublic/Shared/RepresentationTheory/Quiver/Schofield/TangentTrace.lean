/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.MvPolynomial.Funext

/-! # The target Euler weight of a Schofield tangent trace -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

private theorem tangentTrace_change {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    (A H L R : Matrix I I k) :
    Matrix.trace ((L * A * R).adjugate * (L * H * R)) =
      (L.det * R.det) * Matrix.trace (A.adjugate * H) := by
  have he : (L * A * R).adjugate * (L * H * R) =
      L.det • (R.adjugate * (A.adjugate * H) * R) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      _ = R.adjugate * A.adjugate * (L.adjugate * L) * H * R := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc R.adjugate]
  rw [he, Matrix.trace_smul, Matrix.trace_mul_comm _ R, ← Matrix.mul_assoc R,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, mul_assoc]

variable {Q k : Type} [Field k] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
private theorem eval_sourceTangentTrace (τ : AIdx a b ≃ VIdx a b)
    (U ξ : CoordRep k Q a) (W : CoordRep k Q b) :
    eval (arrowCoords b b k W)
        (Matrix.trace ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ ξ)) =
      Matrix.trace (((diffMatrix U W).submatrix id τ).adjugate *
        (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ) := by
  let φ := eval (arrowCoords b b k W)
  have he : (rightSchofieldMatrix τ U).adjugate.map φ =
      ((diffMatrix U W).submatrix id τ).adjugate := by
    rw [← eval_rightSchofieldMatrix]
    exact φ.map_adjugate _
  have hx : (sourceExtensionBlock τ ξ).map φ =
      (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ :=
    Matrix.ext fun _ _ ↦ eval_C _
  dsimp only [φ] at he hx
  simp only [AddMonoidHom.map_trace, Matrix.map_mul, he, hx]

open Classical in
/-- The tangent trace with one adjugate transforms by the target Euler weight. -/
theorem sourceTangentTrace_mem [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (U ξ : CoordRep k Q a) :
    Matrix.trace ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ ξ) ∈
      semiInvariants k b (coordLeftEulerWeight a) := by
  intro g
  refine MvPolynomial.funext fun x ↦ ?_
  obtain ⟨W, rfl⟩ : ∃ W : CoordRep k Q b, arrowCoords b b k W = x :=
    (arrowCoords b b k).surjective x
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C, weightCharacter_coordLeftEulerWeight,
    eval_sourceTangentTrace, eval_sourceTangentTrace]
  obtain ⟨L, R, hd, he, _⟩ := square_gauge_quadratic τ g⁻¹
  have h0 : (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ =
      L * (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ * R := by
    simpa only [smul_zero] using he ξ 0
  rw [he U W, ← hd]
  conv_lhs => rw [h0]
  exact tangentTrace_change _ _ _ _

end Quiver.RepSpace
