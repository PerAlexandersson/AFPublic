/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! # Constant bases for a polynomial perturbation of a singular matrix -/

public section

noncomputable section

namespace Matrix

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Constant row and column bases, with the residual coordinates explicitly indexed. -/
structure ConstantRankNormalization (A : Matrix ι ι K) (s : ℕ) where
  regular : ℕ
  index : ι ≃ Fin regular ⊕ Fin s
  left : Matrix ι ι K
  right : Matrix ι ι K
  left_isUnit : IsUnit left
  right_isUnit : IsUnit right
  normal : left * A * right = (fromBlocks 1 0 0 0).submatrix index index

namespace ConstantRankNormalization

variable {A : Matrix ι ι K} {s : ℕ}

/-- Rank plus residual dimension is the only premise of constant-basis existence. -/
theorem exists_of_corank (A : Matrix ι ι K) (s : ℕ)
    (h : A.rank + s = Fintype.card ι) : Nonempty (ConstantRankNormalization A s) := by
  have hs : s = Fintype.card ι - A.rank := by lia
  subst s
  obtain ⟨V, U, e, hV, hU, he⟩ := A.exists_rank_normal_form
  exact ⟨⟨A.rank, e, V, U, hV, hU, he⟩⟩

/-- Apply exactly the same constant changes to the polynomial perturbation. -/
def perturbation (q : ConstantRankNormalization A s) (L : Matrix ι ι (MvPolynomial σ K)) :
    Matrix (Fin q.regular ⊕ Fin s) (Fin q.regular ⊕ Fin s) (MvPolynomial σ K) :=
  (q.left.map MvPolynomial.C * L * q.right.map MvPolynomial.C).submatrix
    q.index.symm q.index.symm

/-- The determinant factor remembers both constant changes of bases. -/
def determinantUnit (q : ConstantRankNormalization A s) : Kˣ :=
  (Units.mk0 (q.left.det * q.right.det) (mul_ne_zero
    ((isUnit_iff_isUnit_det _).mp q.left_isUnit).ne_zero
    ((isUnit_iff_isUnit_det _).mp q.right_isUnit).ne_zero))⁻¹

/-- Constant row/column multiplication preserves homogeneous entries of every degree. -/
theorem perturbation_isHomogeneous (q : ConstantRankNormalization A s)
    (L : Matrix ι ι (MvPolynomial σ K)) (n : ℕ)
    (hL : ∀ i j, (L i j).IsHomogeneous n) :
    ∀ i j, (q.perturbation L i j).IsHomogeneous n := by
  intro i j
  change (∑ b, (∑ a, MvPolynomial.C (q.left (q.index.symm i) a) * L a b) *
    MvPolynomial.C (q.right b (q.index.symm j))).IsHomogeneous n
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ ?_
  rw [mul_comm]
  exact MvPolynomial.IsHomogeneous.C_mul
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ (hL a b).C_mul _) _

/-- The constant normal form after reindexing to regular plus residual coordinates. -/
theorem normal_reindex (q : ConstantRankNormalization A s) :
    (q.left * A * q.right).submatrix q.index.symm q.index.symm =
      fromBlocks (1 : Matrix (Fin q.regular) (Fin q.regular) K) 0 0
        (0 : Matrix (Fin s) (Fin s) K) := by
  rw [q.normal]
  ext i j
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transfer constant normalizations across independent row and column enumerations.
The column permutation is absorbed into the right change of bases. -/
@[expose]
def of_submatrix {J : Type*} [Fintype J] [DecidableEq J] {B : Matrix J J K}
    (q : ConstantRankNormalization B s) (er ec : J ≃ ι)
    (h : A.submatrix er ec = B) : ConstantRankNormalization A s where
  regular := q.regular
  index := er.symm.trans q.index
  left := q.left.submatrix er.symm er.symm
  right := q.right.submatrix ec.symm er.symm
  left_isUnit := by exact (isUnit_submatrix_equiv er.symm er.symm).mpr q.left_isUnit
  right_isUnit := by exact (isUnit_submatrix_equiv ec.symm er.symm).mpr q.right_isUnit
  normal := by
    calc
      _ = (q.left * A.submatrix er ec * q.right).submatrix er.symm er.symm := by
        rw [← submatrix_mul_equiv _ _ er.symm ec.symm er.symm,
          ← submatrix_mul_equiv _ _ er.symm er.symm ec.symm]
        simp
      _ = _ := by
        rw [h, q.normal]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transformed coefficient matrix is unchanged by transferring the constant bases
from independently enumerated rows and columns. -/
theorem of_submatrix_entry {J : Type*} [Fintype J] [DecidableEq J] {B : Matrix J J K}
    (q : ConstantRankNormalization B s) (er ec : J ≃ ι) (h : A.submatrix er ec = B)
    (E : Matrix ι ι K) (a b : Fin q.regular ⊕ Fin s) :
    ((q.of_submatrix er ec h).left * E * (q.of_submatrix er ec h).right)
      ((q.of_submatrix er ec h).index.symm a) ((q.of_submatrix er ec h).index.symm b) =
      (q.left * E.submatrix er ec * q.right) (q.index.symm a) (q.index.symm b) := by
  have he : ((q.of_submatrix er ec h).left * E *
      (q.of_submatrix er ec h).right).submatrix er er =
      q.left * E.submatrix er ec * q.right := by
    rw [← submatrix_mul_equiv _ _ er ec er, ← submatrix_mul_equiv _ _ er er ec]
    simp [of_submatrix]
  exact congrArg (fun M ↦ M (q.index.symm a) (q.index.symm b)) he

set_option backward.isDefEq.respectTransparency false in
/-- The normalized constant part is exactly the identity and the residual zero block. -/
theorem normal_add_perturbation (q : ConstantRankNormalization A s)
    (L : Matrix ι ι (MvPolynomial σ K)) :
    (fromBlocks (1 : Matrix (Fin q.regular) (Fin q.regular) K) 0 0
      (0 : Matrix (Fin s) (Fin s) K)).map MvPolynomial.C + q.perturbation L =
      (q.left.map MvPolynomial.C * (A.map MvPolynomial.C + L) *
        q.right.map MvPolynomial.C).submatrix q.index.symm q.index.symm := by
  have h : (q.left.map MvPolynomial.C * A.map MvPolynomial.C *
      q.right.map MvPolynomial.C).submatrix q.index.symm q.index.symm =
      (fromBlocks (1 : Matrix (Fin q.regular) (Fin q.regular) K) 0 0
        (0 : Matrix (Fin s) (Fin s) K)).map (MvPolynomial.C : K →+* MvPolynomial σ K) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, q.normal]
    ext i j
    simp
  rw [mul_add, add_mul]
  exact congrArg (fun M ↦ M + q.perturbation L) h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Exact determinant comparison over the polynomial ring, with a nonzero constant unit. -/
theorem det_eq (q : ConstantRankNormalization A s) (L : Matrix ι ι (MvPolynomial σ K)) :
    (A.map MvPolynomial.C + L).det = MvPolynomial.C (q.determinantUnit : K) *
      ((fromBlocks (1 : Matrix (Fin q.regular) (Fin q.regular) K) 0 0
        (0 : Matrix (Fin s) (Fin s) K)).map MvPolynomial.C + q.perturbation L).det := by
  have hC (M : Matrix ι ι K) : (M.map (MvPolynomial.C : K →+* MvPolynomial σ K)).det =
      MvPolynomial.C M.det := by
    simpa only [RingHom.mapMatrix_apply] using (MvPolynomial.C.map_det M).symm
  rw [q.normal_add_perturbation, det_submatrix_equiv_self, det_mul, det_mul, hC, hC]
  have hne : q.left.det * q.right.det ≠ 0 := mul_ne_zero
    ((isUnit_iff_isUnit_det _).mp q.left_isUnit).ne_zero
    ((isUnit_iff_isUnit_det _).mp q.right_isUnit).ne_zero
  simp only [determinantUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
  symm
  calc
    _ = MvPolynomial.C ((q.left.det * q.right.det)⁻¹ *
        (q.left.det * q.right.det)) * (A.map MvPolynomial.C + L).det := by
      simp only [map_mul]
      ring
    _ = _ := by rw [inv_mul_cancel₀ hne, map_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- A polynomial linear pencil is transformed by applying the constant bases to each
coefficient matrix. This also identifies every residual coefficient explicitly. -/
theorem perturbation_pencil [Fintype σ] (q : ConstantRankNormalization A s)
    (E : σ → Matrix ι ι K) :
    q.perturbation (∑ i, (MvPolynomial.X i : MvPolynomial σ K) •
      (E i).map (MvPolynomial.C : K →+* MvPolynomial σ K)) =
      ∑ i, (MvPolynomial.X i : MvPolynomial σ K) •
        ((q.left * E i * q.right).submatrix q.index.symm q.index.symm).map
          (MvPolynomial.C : K →+* MvPolynomial σ K) := by
  simp only [perturbation, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.map_mul]
  ext a b
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]

end ConstantRankNormalization

end Matrix
