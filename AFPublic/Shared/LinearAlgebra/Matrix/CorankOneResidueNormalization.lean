/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialRankNormalization
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue

/-! # Nonzero residual entries after constant corank-one normalization -/

public section

noncomputable section

namespace Matrix

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Multiply away the outer adjugates to recover the original residue up to determinants. -/
theorem adjugate_residue_change_bases (A V U : Matrix I I K) (B W T : Matrix J J K)
    (E : Matrix I J K) :
    U * ((V * A * U).adjugate * (V * E * T) * (W * B * T).adjugate) * W =
      (U.det * V.det * T.det * W.det) • (A.adjugate * E * B.adjugate) := by
  simp only [adjugate_mul_distrib]
  calc
    _ = (U * U.adjugate) * A.adjugate * (V.adjugate * V) * E *
        (T * T.adjugate) * B.adjugate * (W.adjugate * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [mul_adjugate, adjugate_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one,
        smul_smul]
      congr 1
      ring

private theorem adjugate_normal_corank_one (r : ℕ) :
    (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin 1) (Fin 1) K)).adjugate =
      diagonal (fun a : Fin r ⊕ Fin 1 ↦ if a = Sum.inr 0 then 1 else 0) := by
  have hd : fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin 1) (Fin 1) K) =
      diagonal (fun a : Fin r ⊕ Fin 1 ↦ if a = Sum.inr 0 then 0 else 1) := by
    ext (i | i) (j | j) <;> simp [diagonal_apply, Matrix.one_apply, Fin.eq_zero]
  rw [hd, adjugate_diagonal]
  apply congrArg diagonal
  funext a
  by_cases ha : a = Sum.inr 0
  · subst a
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro b hb
    exact ite_eq_right (Finset.ne_of_mem_erase hb)
  · rw [ite_eq_right ha]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩)
    simp

namespace ConstantRankNormalization

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero raw adjugate product gives a nonzero residual scalar in any chosen
constant corank-one bases on the two differentials. -/
theorem residual_ne_zero {A : Matrix I I K} {B : Matrix J J K}
    (q : ConstantRankNormalization A 1) (q' : ConstantRankNormalization B 1)
    (E : Matrix I J K) (h : A.adjugate * E * B.adjugate ≠ 0) :
    (q.left * E * q'.right) (q.index.symm (Sum.inr 0))
      (q'.index.symm (Sum.inr 0)) ≠ 0 := by
  intro hz
  let F := (q.left * E * q'.right).submatrix q.index.symm q'.index.symm
  have hprod : ((q.left * A * q.right).adjugate * (q.left * E * q'.right) *
      (q'.left * B * q'.right).adjugate).submatrix q.index.symm q'.index.symm = 0 := by
    rw [← submatrix_mul_equiv _ _ q.index.symm q'.index.symm q'.index.symm,
      ← submatrix_mul_equiv _ _ q.index.symm q.index.symm q'.index.symm,
      ← adjugate_submatrix_equiv_self, ← adjugate_submatrix_equiv_self,
      q.normal_reindex, q'.normal_reindex, adjugate_normal_corank_one, adjugate_normal_corank_one]
    change (diagonal (fun a ↦ if a = Sum.inr 0 then (1 : K) else 0) * F *
      diagonal (fun b ↦ if b = Sum.inr 0 then (1 : K) else 0)) = 0
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs with ha hb <;> simp_all [F]
  have hzero : (q.left * A * q.right).adjugate * (q.left * E * q'.right) *
      (q'.left * B * q'.right).adjugate = 0 := by
    ext a b
    simpa using
      congrFun (congrFun hprod (q.index a)) (q'.index b)
  have he := adjugate_residue_change_bases A q.left q.right B q'.left q'.right E
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at he
  have hscalar : q.right.det * q.left.det * q'.right.det * q'.left.det ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      ((isUnit_iff_isUnit_det _).mp q.right_isUnit).ne_zero
      ((isUnit_iff_isUnit_det _).mp q.left_isUnit).ne_zero)
      ((isUnit_iff_isUnit_det _).mp q'.right_isUnit).ne_zero)
      ((isUnit_iff_isUnit_det _).mp q'.left_isUnit).ne_zero
  exact h ((smul_eq_zero.mp he.symm).resolve_left hscalar)

set_option backward.isDefEq.respectTransparency false in
/-- The same result with dependent one-element residual index sets. -/
theorem residual_ne_zero_of_eq_one {A : Matrix I I K} {B : Matrix J J K} {s s' : ℕ}
    (q : ConstantRankNormalization A s) (q' : ConstantRankNormalization B s')
    (hs : s = 1) (hs' : s' = 1) (i : Fin s) (j : Fin s')
    (E : Matrix I J K) (h : A.adjugate * E * B.adjugate ≠ 0) :
    (q.left * E * q'.right) (q.index.symm (Sum.inr i))
      (q'.index.symm (Sum.inr j)) ≠ 0 := by
  subst s; subst s'
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact q.residual_ne_zero q' E h

end ConstantRankNormalization

end Matrix
