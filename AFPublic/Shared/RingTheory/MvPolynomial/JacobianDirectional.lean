/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # The Jacobian as a directional Taylor coefficient -/

public section

namespace TauCeti

open MvPolynomial Matrix

/-- The directional derivative is the linear coefficient of substitution along a line. -/
theorem jacobiMatrixAt_mulVec_apply_eq_coeff_one {K σ τ : Type*} [CommRing K] [Fintype σ]
    (P : τ → MvPolynomial σ K) (v w : σ → K) (i : τ) :
    (jacobiMatrixAt P v *ᵥ w) i =
      (MvPolynomial.aeval (fun j ↦ Polynomial.C (v j) + Polynomial.X * Polynomial.C (w j))
        (P i)).coeff 1 := by
  classical
  let c : K →+* Polynomial K := Polynomial.C
  let t : σ → Polynomial K := fun j ↦ Polynomial.C (v j)
  let x : σ → Polynomial K := fun j ↦ t j + Polynomial.X * Polynomial.C (w j)
  have heval (q : MvPolynomial σ K) : eval t (map c q) = Polynomial.C (eval v q) := by
    rw [eval_map, eval₂_comp c v q]
    rfl
  have h := mul_dvd_eval_sub_eval_sub_sum_pderiv (map c (P i))
    (d := Polynomial.X) (e := Polynomial.X) (t := t) (x := t) (x' := x)
    (fun j ↦ by simp) (dvd_refl _)
    (fun j ↦ by simp only [x, add_sub_cancel_left]; exact dvd_mul_right _ _)
  rw [← pow_two] at h
  have hcoeff := (Polynomial.X_pow_dvd_iff.mp h) 1 (by lia)
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, pderiv_map, heval,
    x, add_sub_cancel_left, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, sub_zero] at hcoeff
  have hline : eval x (map c (P i)) = MvPolynomial.aeval x (P i) := by
    rw [eval_map, aeval_def]
    rfl
  rw [hline] at hcoeff
  simpa only [mulVec, dotProduct, jacobiMatrixAt_apply] using (sub_eq_zero.mp hcoeff).symm

end TauCeti
