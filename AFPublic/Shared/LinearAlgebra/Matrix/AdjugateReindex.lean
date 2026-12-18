/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Adjugate vanishing under reindexing

A rectangularly indexed matrix with equivalent row and column types has
vanishing adjugate independently of the choice of common index type.
-/

public section

namespace Matrix

/-- Vanishing of the adjugate is preserved by independent reindexing of rows and columns. -/
theorem adjugate_zero_submatrix {R I J K : Type} [Field R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I K R) (τ : I ≃ K)
    (h : (M.submatrix id τ).adjugate = 0) (e : J ≃ I) (f : J ≃ K) :
    (M.submatrix e f).adjugate = 0 := by
  let N := M.submatrix id τ
  let d := f.trans τ.symm
  have hN : (N.submatrix e e).adjugate = 0 := by
    rw [adjugate_submatrix_equiv_self, show N.adjugate = 0 from h, submatrix_zero]
    rfl
  have hm : M.submatrix e f = N.submatrix e e * (1 : Matrix I I R).submatrix e d := by
    rw [submatrix_mul_equiv, Matrix.mul_one]
    ext i j
    simp [N, d]
  rw [hm, adjugate_mul_distrib, hN, Matrix.mul_zero]

end Matrix
