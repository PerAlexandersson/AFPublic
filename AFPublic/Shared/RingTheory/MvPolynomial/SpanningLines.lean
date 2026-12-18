/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
import Mathlib.Tactic

/-! # Detecting full rank with affine lines -/

public section

namespace MvPolynomial

variable {k α β : Type} [Field k] [Infinite k] [Fintype β]

private theorem jacobian_line (F : α → MvPolynomial β k) (v : β → k) (c y : α → k)
    (h : ∀ t : k, (fun i => eval (t • v) (F i)) = c + t • y) :
    (TauCeti.jacobiMatrixAt F 0).mulVec v = y := by
  funext i
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one]
  have he : aeval (fun j => Polynomial.C ((0 : β → k) j) +
      Polynomial.X * Polynomial.C (v j)) (F i) =
      Polynomial.C (c i) + Polynomial.X * Polynomial.C (y i) := by
    refine Polynomial.funext fun t ↦ ?_
    trans eval (t • v) (F i)
    · rw [aeval_def]
      change (Polynomial.evalRingHom t) (eval₂Hom _ _ (F i)) = _
      rw [map_eval₂Hom]
      apply eval₂Hom_congr
      · ext
        simp
      · funext j
        simp only [Pi.zero_apply, map_zero, zero_add, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      · rfl
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact congrFun (h t) i
  rw [he]
  simp

omit [Fintype β] in
/-- Two families of affine lines with jointly spanning slopes give
a full Jacobian minor at zero. -/
theorem exists_minor_of_spanning_lines [Finite β] [Fintype α] [DecidableEq α]
    (F : α → MvPolynomial β k) (c : α → k)
    (h : ∀ y : α → k, ∃ (v w : β → k) (z u : α → k), z + u = y ∧
      (∀ t : k, (fun i => eval (t • v) (F i)) = c + t • z) ∧
      (∀ t : k, (fun i => eval (t • w) (F i)) = c + t • u)) :
    ∃ e : α ↪ β, constantCoeff (polynomialJacobianMinor F e) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite β
  let M := TauCeti.jacobiMatrixAt F 0
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨v, w, z, u, rfl, hv, hw⟩ := h y
    exact ⟨v + w, (Matrix.mulVec_add M v w).trans
      (congrArg₂ (· + ·) (jacobian_line F v c z hv) (jacobian_line F w c u hw))⟩
  have hi : LinearIndependent k M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row]
    exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp hs).symm
  obtain ⟨e, he⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero_of_field.mp hi
  refine ⟨e, ?_⟩
  have hm : (eval 0).mapMatrix (Matrix.of fun i j => pderiv (e i) (F j)) =
      (M.submatrix id e).transpose := by
    apply Matrix.ext
    intro i j
    simp [M, TauCeti.jacobiMatrixAt_apply]
  rw [← eval_zero, polynomialJacobianMinor, RingHom.map_det, hm, Matrix.det_transpose]
  exact he

end MvPolynomial
