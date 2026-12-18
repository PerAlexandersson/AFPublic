/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import AFPublic.Shared.LinearAlgebra.Matrix.DoubleAdjugate

/-!
# Adjugate of a block upper triangular matrix

The off-diagonal block is the negative of the off-diagonal block multiplied
by the two diagonal adjugates on their respective sides.
-/

public section

namespace Matrix

private theorem adjugate_upper_blocks_of_det_ne_zero {R I J : Type} [CommRing R] [IsDomain R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (fromBlocks A H 0 B).adjugate =
      fromBlocks (B.det • A.adjugate) (-(A.adjugate * H * B.adjugate))
        0 (A.det • B.adjugate) := by
  apply left_matrix_cancel_of_det_ne_zero (fromBlocks A H 0 B)
  · rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hA hB
  · rw [mul_adjugate, det_fromBlocks_zero₂₁, fromBlocks_multiply,
      ← fromBlocks_one (l := I) (m := J), fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add, add_zero, smul_zero,
      Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, mul_comm B.det A.det, neg_add_cancel]

/-- The adjugate of a block upper triangular matrix, including singular diagonal blocks. -/
theorem adjugate_upper_blocks {R I J : Type} [Field R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R) :
    (fromBlocks A H 0 B).adjugate =
      fromBlocks (B.det • A.adjugate) (-(A.adjugate * H * B.adjugate))
        0 (A.det • B.adjugate) := by
  let e : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hdiag {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
      (charmatrix (-M)).map e = M := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [e, *]
  have hH : (H.map Polynomial.C).map e = H := by
    ext i j
    simp [e]
  have h := adjugate_upper_blocks_of_det_ne_zero (charmatrix (-A)) (charmatrix (-B))
    (H.map Polynomial.C) (charpoly_monic (-A)).ne_zero (charpoly_monic (-B)).ne_zero
  have he := congrArg (fun M : Matrix (I ⊕ J) (I ⊕ J) (Polynomial R) ↦ M.map e) h
  have ha {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial R)) :
      M.adjugate.map e = (M.map e).adjugate :=
    e.map_adjugate M
  have hd {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial R)) :
      e M.det = (M.map e).det :=
    e.map_det M
  simpa only [ha, fromBlocks_map, Matrix.map_zero _ (map_zero e),
    Matrix.map_smul' _ _ _ (map_mul e), hd, Matrix.map_neg _ (map_neg e), Matrix.map_mul, hdiag,
    hH] using he

end Matrix
