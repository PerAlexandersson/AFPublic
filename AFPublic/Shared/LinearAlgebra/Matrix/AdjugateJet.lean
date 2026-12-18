/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialResolvent

/-! # First variation of the adjugate along a matrix line -/

public section

namespace Matrix

open Polynomial

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The first derivative of the adjugate in the direction of a matrix. -/
@[expose] noncomputable def adjugateJet (A J : Matrix I I F) : Matrix I I F :=
  ((A.map C + (X : F[X]) • J.map C).adjugate).map (fun p ↦ (derivative p).eval 0)

omit [DecidableEq I] in
private theorem derivativeAtZero_mul (P Q : Matrix I I F[X]) :
    ((P * Q).map derivative).map (evalRingHom 0) =
      (P.map derivative).map (evalRingHom 0) * Q.map (evalRingHom 0) +
        P.map (evalRingHom 0) * (Q.map derivative).map (evalRingHom 0) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, derivative_sum, derivative_mul,
    coe_evalRingHom, eval_finsetSum, eval_add, eval_mul, Finset.sum_add_distrib]

/-- A tangent direction to a determinant fiber satisfies both differentiated
adjugate identities with zero right-hand side. -/
theorem adjugateJet_equations (A J : Matrix I I F) (h : (A.adjugate * J).trace = 0) :
    A * adjugateJet A J + J * A.adjugate = 0 ∧
      adjugateJet A J * A + A.adjugate * J = 0 := by
  let M : Matrix I I F[X] := A.map C + (X : F[X]) • J.map C
  let ε := evalRingHom (0 : F)
  have hM : M.map ε = A := by
    apply Matrix.ext
    intro i j
    simp [M, ε, smul_eq_mul]
  have hJ : (M.map derivative).map ε = J := by
    apply Matrix.ext
    intro i j
    simp [M, ε, smul_eq_mul, derivative_mul]
  have hA : M.adjugate.map ε = A.adjugate := by
    rw [← hM]
    exact ε.map_adjugate M
  have hD : (M.adjugate.map derivative).map ε = adjugateJet A J := rfl
  have hz : (derivative M.det).eval 0 = 0 := by
    change ε (derivative M.det) = _
    rw [PolynomialResolvent.derivative_det_eq_trace, AddMonoidHom.map_trace, Matrix.map_mul,
      hA, hJ]
    exact h
  have hzero : ((M.det • (1 : Matrix I I F[X])).map derivative).map ε = 0 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [hij, smul_eq_mul, ε, hz]
  have hl := congrArg (fun N : Matrix I I F[X] ↦ (N.map derivative).map ε) (mul_adjugate M)
  have hr := congrArg (fun N : Matrix I I F[X] ↦ (N.map derivative).map ε) (adjugate_mul M)
  rw [derivativeAtZero_mul, hJ, hA, hM, hD, hzero] at hl
  rw [derivativeAtZero_mul, hD, hM, hA, hJ, hzero] at hr
  exact ⟨(add_comm _ _).trans hl, hr⟩

end Matrix
