/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Degree bounds for a primitive kernel vector

For a polynomial matrix with one extra column and full row rank, a primitive kernel vector
has coordinates dividing the corresponding maximal cofactors. Entry degree bounds therefore
give a degree bound for each coordinate.
-/

namespace Matrix

open MvPolynomial

variable {k σ : Type*} [Field k] {n : ℕ}

private theorem totalDegree_fin_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ k))
    (b : Fin n → ℕ) (hb : ∀ i j, (A i j).totalDegree ≤ b i) : A.det.totalDegree ≤ ∑ i, b i := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun p _ ↦ ?_
  have hsign : (↑↑(Equiv.Perm.sign p) : MvPolynomial σ k) =
      C (↑↑(Equiv.Perm.sign p) : k) := by
    simp only [map_intCast]
  rw [hsign]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum fun j _ ↦ hb (p j) j).trans_eq (Equiv.sum_comp p b)

public section

/-- Each complementary minor uses one entry from every row, so the sum of
the row degree bounds controls each coordinate of a primitive kernel vector. -/
theorem totalDegree_le_of_primitive_kernel_rows
    (M : Matrix (Fin n) (Fin (n + 1)) (MvPolynomial σ k))
    (w : Fin (n + 1) → MvPolynomial σ k) (hw : w 0 ≠ 0)
    (hg : ∀ f, (∀ i, f ∣ w i) → IsUnit f) (he : ∀ j, ∑ i, M j i * w i = 0)
    (hd : (M.submatrix id Fin.succ).det ≠ 0) (b : Fin n → ℕ)
    (hb : ∀ j i, (M j i).totalDegree ≤ b j) : ∀ i, (w i).totalDegree ≤ ∑ i, b i := by
  let A := M.submatrix id Fin.succ
  let c : Fin n → MvPolynomial σ k := fun j => -M j 0
  let v : Fin n → MvPolynomial σ k := fun i => w i.succ
  have hAv : A *ᵥ v = w 0 • c := by
    funext j
    have hj := he j
    rw [Fin.sum_univ_succ] at hj
    simp only [Matrix.mulVec, dotProduct, A, v, submatrix_apply, id_eq, Pi.smul_apply,
      smul_eq_mul, c]
    rw [mul_neg, mul_comm (w 0) (M j 0), eq_neg_iff_add_eq_zero, add_comm]
    exact hj
  have hAdj := congrArg (fun x => A.adjugate *ᵥ x) hAv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at hAdj
  have hcramer (i : Fin n) : A.det * w i.succ = w 0 * (A.updateCol i c).det := by
    simpa only [Pi.smul_apply, smul_eq_mul, v, ← cramer_eq_adjugate_mulVec, cramer_apply]
      using congrFun hAdj i
  have hdiv (i : Fin (n + 1)) : w 0 ∣ A.det * w i := by
    cases i using Fin.cases with
    | zero => exact dvd_mul_left _ _
    | succ i => exact ⟨_, hcramer i⟩
  let _ : NormalizedGCDMonoid (MvPolynomial σ k) := Classical.choice inferInstance
  have hunit : IsUnit (Finset.univ.gcd w) :=
    hg _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))
  have hdiv_det : w 0 ∣ A.det := by
    apply hunit.dvd_mul_right.mp
    rw [← (Finset.gcd_mul_left' Finset.univ w A.det).dvd_iff_dvd_right]
    exact Finset.dvd_gcd fun i _ => hdiv i
  have hAb (j i : Fin n) : (A j i).totalDegree ≤ b j := by
    simpa only [A, submatrix_apply, id_eq] using hb j i.succ
  intro i
  cases i using Fin.cases with
  | zero =>
    exact (totalDegree_le_of_dvd_of_isDomain hdiv_det hd).trans (totalDegree_fin_det_le A b hAb)
  | succ i =>
    by_cases hz : w i.succ = 0
    · simp [hz]
    obtain ⟨q, hq⟩ := hdiv_det
    have hq0 : q ≠ 0 := fun hq0 ↦ hd (by rw [hq, hq0, mul_zero])
    have hminor : (A.updateCol i c).det = q * w i.succ := by
      have hi := hcramer i
      rw [hq, mul_assoc] at hi
      exact (mul_left_cancel₀ hw hi).symm
    have hdvd : w i.succ ∣ (A.updateCol i c).det := ⟨q, hminor.trans (mul_comm _ _)⟩
    have hminor0 : (A.updateCol i c).det ≠ 0 := hminor ▸ mul_ne_zero hq0 hz
    refine (totalDegree_le_of_dvd_of_isDomain hdvd hminor0).trans ?_
    apply totalDegree_fin_det_le
    intro j i'
    obtain rfl | hi := eq_or_ne i' i
    · simpa only [updateCol_self, c, totalDegree_neg] using hb j 0
    · simpa only [updateCol_ne hi] using hAb j i'

end

end Matrix
