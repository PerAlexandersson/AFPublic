/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Nonzero adjugate products detect actual kernel-to-cokernel maps -/

public section

namespace Matrix

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A nonzero adjugate residue gives a genuine nonzero kernel-to-cokernel class.
The vector is the indicated column of the second adjugate. -/
theorem exists_kernel_vector_of_adjugate_residue_ne_zero (A : Matrix I I K)
    (B : Matrix J J K) (E : Matrix I J K) (hA : A.det = 0) (hB : B.det = 0)
    (i : I) (j : J) (h : (A.adjugate * E * B.adjugate) i j ≠ 0) :
    ∃ x : J → K, B *ᵥ x = 0 ∧ E *ᵥ x ∉ LinearMap.range A.mulVecLin := by
  classical
  let v : J → K := Pi.single j 1
  let x := B.adjugate *ᵥ v
  refine ⟨x, ?_, ?_⟩
  · simp only [x, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hB, zero_smul,
      Matrix.zero_mulVec]
  · rintro ⟨y, hy⟩
    have hz : (A.adjugate * E * B.adjugate) *ᵥ v = 0 := by
      calc
        _ = A.adjugate *ᵥ (E *ᵥ x) := by
          simp only [x, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A.adjugate *ᵥ (A *ᵥ y) := congrArg (fun z ↦ A.adjugate *ᵥ z) hy.symm
        _ = 0 := by
          simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hA, zero_smul,
            Matrix.zero_mulVec]
    have he := congrFun hz i
    exact h (by simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply] using he)

/-- Singular matrices with a nonzero adjugate have corank exactly one. -/
theorem rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero (A : Matrix I I K)
    (hdet : A.det = 0) (hadj : A.adjugate ≠ 0) : A.rank + 1 = Fintype.card I := by
  have hle := A.rank_le_card_width
  have hlt : A.rank ≠ Fintype.card I := by
    intro he
    have hu := mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr he)
    exact ((isUnit_iff_isUnit_det A).mp hu).ne_zero hdet
  have hcor : ¬ A.rank + 2 ≤ Fintype.card I :=
    fun hc ↦ hadj (adjugate_eq_zero_of_rank_add_two_le A hc)
  lia

/-- Nonzero residue witnesses already impose the simple-corank condition on both
cycle vertices. No additional generic smoothness premise is needed at that tuple. -/
theorem coranks_one_of_adjugate_residue_ne_zero (A : Matrix I I K) (B : Matrix J J K)
    (E : Matrix I J K) (hA : A.det = 0) (hB : B.det = 0)
    (i : I) (j : J) (h : (A.adjugate * E * B.adjugate) i j ≠ 0) :
    A.rank + 1 = Fintype.card I ∧ B.rank + 1 = Fintype.card J := by
  have hneA : A.adjugate ≠ 0 := by
    intro hz
    exact h (by rw [hz, Matrix.zero_mul, Matrix.zero_mul]; rfl)
  have hneB : B.adjugate ≠ 0 := by
    intro hz
    exact h (by rw [hz, Matrix.mul_zero]; rfl)
  exact ⟨rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero A hA hneA,
    rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero B hB hneB⟩

end Matrix
