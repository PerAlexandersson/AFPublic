/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Partial derivatives of determinants and corank

## Main declarations

* `Matrix.pderiv_det`: Jacobi's cofactor formula over an arbitrary commutative ring.
* `Matrix.adjugate_eq_zero_of_rank_add_two_le`: corank at least two kills the adjugate.
* `Matrix.eval_pderiv_det_eq_zero_of_rank_add_two_le`: all first derivatives vanish at
  a specialization of corank at least two.
* `Matrix.rank_add_one_eq_card_of_eval_pderiv_det_ne_zero`: a singular specialization with
  a nonzero first derivative has corank one.

These are the linear algebra inputs to the companion's
`fixed-persistence-and-equal-dimensional-multiplication`,
`ordered-ordinary-pairs-in-a-doubly-transitive-cover`, and `local-lemma-4`.
The corank statements are pointwise; genericity and reducedness are separate inputs.
-/

open scoped BigOperators

namespace Matrix

variable {n σ R K : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private theorem pderiv_prod [CommRing R] (s : σ) (t : Finset n)
    (f : n → MvPolynomial σ R) :
    MvPolynomial.pderiv s (∏ i ∈ t, f i) =
      ∑ i ∈ t, MvPolynomial.pderiv s (f i) * ∏ j ∈ t.erase i, f j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha]
    simp only [Finset.erase_insert, ha, not_false_eq_true]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert]
    · ring
    · exact fun h => ha (Finset.mem_of_mem_erase h)

public section

/-- The derivative of a determinant is the sum obtained by differentiating each row in turn. -/
theorem pderiv_det_eq_sum_updateRow [CommRing R] (A : Matrix n n (MvPolynomial σ R)) (s : σ) :
    MvPolynomial.pderiv s A.det =
      ∑ i, (A.updateRow i (fun j => MvPolynomial.pderiv s (A i j))).det := by
  classical
  rw [← det_transpose, det_apply]
  simp only [map_sum, Derivation.map_smul_of_tower, pderiv_prod, transpose_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← det_transpose (A.updateRow i _), det_apply, transpose_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [updateRow_self]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [updateRow_ne (Finset.ne_of_mem_erase hj)]

/-- Jacobi's formula for a partial derivative of a polynomial determinant. -/
theorem pderiv_det [CommRing R] (A : Matrix n n (MvPolynomial σ R)) (s : σ) :
    MvPolynomial.pderiv s A.det =
      ∑ i, ∑ j, A.adjugate j i * MvPolynomial.pderiv s (A i j) := by
  classical
  rw [pderiv_det_eq_sum_updateRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  rfl

/-- Every cofactor vanishes when the matrix has corank at least two. -/
theorem adjugate_eq_zero_of_rank_add_two_le [Field K] (A : Matrix n n K)
    (h : A.rank + 2 ≤ Fintype.card n) : A.adjugate = 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card n = m + 1 := ⟨Fintype.card n - 1, by lia⟩
  let e : n ≃ Fin (m + 1) := Fintype.equivOfCardEq (hm.trans (Fintype.card_fin _).symm)
  let B := A.reindex e e
  have hB : B.rank + 2 ≤ m + 1 := by
    simpa only [B, rank_reindex, hm] using h
  have hz : B.adjugate = 0 := by
    ext i j
    rw [adjugate_fin_succ_eq_det_submatrix]
    have hd : (B.submatrix j.succAbove i.succAbove).det = 0 := by
      by_contra hn
      have hr := rank_of_det_ne_zero hn
      have hl := rank_submatrix_le B j.succAbove i.succAbove
      rw [hr, Fintype.card_fin] at hl
      lia
    simp [hd]
  change (A.reindex e e).adjugate = 0 at hz
  rw [adjugate_reindex] at hz
  ext i j
  have he := congrArg (fun M => M (e i) (e j)) hz
  simpa only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.zero_apply] using he

/-- At corank at least two every specialized first derivative of the determinant vanishes. -/
theorem eval_pderiv_det_eq_zero_of_rank_add_two_le [Field K]
    (A : Matrix n n (MvPolynomial σ K)) (x : σ → K)
    (h : (A.map (MvPolynomial.eval x)).rank + 2 ≤ Fintype.card n) (s : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv s A.det) = 0 := by
  classical
  have hz := adjugate_eq_zero_of_rank_add_two_le (A.map (MvPolynomial.eval x)) h
  have hc (i j : n) : MvPolynomial.eval x (A.adjugate j i) = 0 := by
    have he := congrArg (fun M => M j i)
      ((MvPolynomial.eval x).map_adjugate A)
    change MvPolynomial.eval x (A.adjugate j i) =
      (A.map (MvPolynomial.eval x)).adjugate j i at he
    rw [he, hz]
    rfl
  simp [pderiv_det, hc]

/-- A singular specialization with a nonzero first derivative has corank exactly one. -/
theorem rank_add_one_eq_card_of_eval_pderiv_det_ne_zero [Field K]
    (A : Matrix n n (MvPolynomial σ K)) (x : σ → K)
    (h0 : MvPolynomial.eval x A.det = 0) {s : σ}
    (hs : MvPolynomial.eval x (MvPolynomial.pderiv s A.det) ≠ 0) :
    (A.map (MvPolynomial.eval x)).rank + 1 = Fintype.card n := by
  classical
  let B := A.map (MvPolynomial.eval x)
  have hdet : B.det = 0 := by
    exact ((MvPolynomial.eval x).map_det A).symm.trans h0
  have hle := B.rank_le_card_width
  have hne : B.rank ≠ Fintype.card n := by
    intro he
    have hu := mulVec_surjective_iff_isUnit.mp
      (mulVec_surjective_iff_rank_eq_card.mpr he)
    exact ((isUnit_iff_isUnit_det B).mp hu).ne_zero hdet
  have hcor : ¬ (B.rank + 2 ≤ Fintype.card n) := fun hh ↦
    hs (eval_pderiv_det_eq_zero_of_rank_add_two_le A x hh s)
  lia

end

end Matrix
