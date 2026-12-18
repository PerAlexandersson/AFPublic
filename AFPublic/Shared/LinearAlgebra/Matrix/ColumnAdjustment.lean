/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-! # Scalar adjustment of a nonzero column in a rank-one jet -/

public section

namespace Matrix

/-- Adjusting the derivative of a nonzero column by that column gives the corresponding
scalar adjustment of the column factor. This is the column calculation in `local-theorem-1`. -/
theorem column_adjustment {F I : Type} [Field F] (B D : Matrix I I F)
    (w v l m : I → F) (hB : B = Matrix.vecMulVec w l)
    (hD : D = Matrix.vecMulVec v l + Matrix.vecMulVec w m)
    (j : I) (hj : (fun i ↦ B i j) ≠ 0) (t : F) :
    ∃ (s u : F), s ≠ 0 ∧ (∀ i, B i j = s * w i) ∧
      ∀ i, D i j + t * B i j = s * (v i + u * w i) := by
  have hBj (i : I) : B i j = w i * l j := by rw [hB, vecMulVec_apply]
  have hl : l j ≠ 0 := by
    intro hz
    apply hj
    funext i
    rw [hBj, hz, mul_zero, Pi.zero_apply]
  have hDj (i : I) : D i j = v i * l j + w i * m j := by
    rw [hD, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
  refine ⟨l j, t + m j / l j, hl, fun i ↦ (hBj i).trans (mul_comm _ _), ?_⟩
  intro i
  rw [hBj, hDj]
  calc
    _ = l j * v i + (l j * t + (m j / l j) * l j) * w i := by
      rw [div_mul_cancel₀ _ hl]
      ring
    _ = _ := by ring

end Matrix
