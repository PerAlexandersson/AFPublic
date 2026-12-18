/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
Crown centered-transfer proof, equation (3).
Proof candidate supplied by Aristotle task 2fe33a70-205b-4eab-b636-b2bfcd1b6883;
ported to the local toolchain and checked independently before integration.
-/

public section

open Polynomial

namespace Matrix.PolynomialResolvent

/-- Jacobi's formula for a matrix of polynomials. -/
theorem derivative_det_eq_trace {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix n n R[X]) :
    derivative A.det = Matrix.trace (Matrix.adjugate A * A.map derivative) := by
  have h1 : Matrix.trace (Matrix.adjugate A * A.map derivative) =
      ∑ i, (A.updateCol i (fun j => derivative (A j i))).det := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [h1]
  simp only [Matrix.det_apply', map_sum, Matrix.updateCol_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivative_intCast_mul, derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hp : ∀ l ∈ Finset.univ.erase i,
      (if l = i then derivative (A (σ l) i) else A (σ l) l) = A (σ l) l :=
    fun l hl => ite_eq_right (Finset.ne_of_mem_erase hl)
  rw [Finset.prod_congr rfl hp, ite_eq_left rfl]
  ring

section Newton

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]

/-- `1 - X • M` as a polynomial matrix. -/
noncomputable abbrev resolventMat (M : Matrix n n K) : Matrix n n K[X] :=
  1 - (X : K[X]) • M.map C

/-- Coefficient matrices of the adjugate of `1 - X • M`. -/
noncomputable def adjCoeff (M : Matrix n n K) (j : ℕ) : Matrix n n K :=
  fun i l => (Matrix.adjugate (resolventMat M) i l).coeff j

theorem adjCoeff_zero (M : Matrix n n K) :
    adjCoeff M 0 = (resolventMat M).det.coeff 0 • (1 : Matrix n n K) := by
  ext i l
  have h := congrArg (fun B : Matrix n n K[X] => (B i l).coeff 0)
    (Matrix.adjugate_mul (resolventMat M))
  simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply, mul_sub,
    coeff_sub] at h
  simp only [adjCoeff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h' : ((resolventMat M).adjugate i l).coeff 0 =
      if i = l then (resolventMat M).det.coeff 0 else 0 := by
    simpa [mul_ite, mul_comm (X : K[X]), ← mul_assoc,
      apply_ite (fun p : K[X] => p.coeff 0), Finset.sum_ite_eq'] using h
  rw [h']
  split_ifs <;> simp

theorem adjCoeff_succ (M : Matrix n n K) (j : ℕ) :
    adjCoeff M (j + 1) = adjCoeff M j * M +
      (resolventMat M).det.coeff (j + 1) • (1 : Matrix n n K) := by
  ext i l
  have h := congrArg (fun B : Matrix n n K[X] => (B i l).coeff (j + 1))
    (Matrix.adjugate_mul (resolventMat M))
  simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply, mul_sub,
    coeff_sub] at h
  simp only [adjCoeff, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp [mul_ite, Finset.sum_sub_distrib, mul_comm (X : K[X]), ← mul_assoc, coeff_mul_X,
    coeff_mul_C, apply_ite (fun p : K[X] => p.coeff (j + 1)), Finset.sum_ite_eq'] at h
  split_ifs at h ⊢ <;> simp at h ⊢ <;> linear_combination h

theorem adjCoeff_eq (M : Matrix n n K) (j : ℕ) :
    adjCoeff M j = ∑ i ∈ Finset.range (j + 1),
      (resolventMat M).det.coeff (j - i) • M ^ i := by
  induction j with
  | zero => simp [adjCoeff_zero]
  | succ j ih =>
    rw [adjCoeff_succ, ih, Finset.sum_range_succ' _ (j + 1), Finset.sum_mul]
    simp only [smul_mul_assoc, ← pow_succ, Nat.sub_zero, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 2
    lia

/-- Newton's identities for `det (1 - X • M)` and the traces of powers of `M`. -/
theorem newton_coeff (M : Matrix n n K) (m : ℕ) :
    (resolventMat M).det.coeff (m + 1) * (m + 1) =
      -∑ i ∈ Finset.range (m + 1),
        (resolventMat M).det.coeff (m - i) * Matrix.trace (M ^ (i + 1)) := by
  have hJ := derivative_det_eq_trace (resolventMat M)
  have hD : (resolventMat M).map derivative = -(M.map C) := by
    ext i l
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [hD, Matrix.mul_neg, Matrix.trace_neg] at hJ
  have h := congrArg (fun p : K[X] => p.coeff m) hJ
  simp only [coeff_derivative, coeff_neg] at h
  rw [h]
  congr 1
  have : (Matrix.trace (Matrix.adjugate (resolventMat M) * M.map C)).coeff m =
      Matrix.trace (adjCoeff M m * M) := by
    simp [Matrix.trace, Matrix.mul_apply, coeff_mul_C, adjCoeff]
  rw [this, adjCoeff_eq, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, ← pow_succ, smul_eq_mul]

end Newton

end Matrix.PolynomialResolvent

end
