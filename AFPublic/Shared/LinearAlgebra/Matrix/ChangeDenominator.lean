/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.ScalarBoundary
import Mathlib.Tactic.Abel

/-! # Changing the denominator of a cleared lift -/

public section

namespace Matrix

variable {R I : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  [Fintype I] [DecidableEq I]

/-- A new numerator satisfies the presentation equation with the new denominator. -/
theorem change_denominator_equation (A J V S T W : Matrix I I R) (s d : R)
    (hf : A.det ≠ 0) (hs : IsRelPrime A.det s)
    (h : s • J + V * A = A * W) (he : d • V = A * S + s • T) :
    ∃ Z, d • J + T * A = A * Z := by
  apply left_image_of_scalar_lift A s hf hs (S := d • W - S * A)
  rw [Matrix.mul_sub, eq_sub_iff_add_eq]
  calc
    s • (d • J + T * A) + A * (S * A) = d • (s • J) + (A * S + s • T) * A := by
      simp only [smul_add, Matrix.add_mul, Matrix.smul_mul, smul_smul,
        mul_comm s d, Matrix.mul_assoc]
      abel
    _ = d • (s • J + V * A) := by rw [← he, smul_add, Matrix.smul_mul]
    _ = A * (d • W) := by rw [h, Matrix.mul_smul]

/-- The same local multiplier still works after a change of denominator. -/
theorem change_denominator_local (A V S T P R' : Matrix I I R) (s d u : R)
    (hf : A.det ≠ 0) (hs : IsRelPrime A.det s)
    (he : d • V = A * S + s • T) (hu : u • V = A * P + s • R') :
    ∃ Z, u • T = A * Z + d • R' := by
  have he' : u • (d • V) = A * (u • S) + s • (u • T) := by
    rw [he, smul_add, Matrix.mul_smul, smul_comm u s]
  have hu' : d • (u • V) = A * (d • P) + s • (d • R') := by
    rw [hu, smul_add, Matrix.mul_smul, smul_comm d s]
  have h : s • (u • T - d • R') = A * (d • P - u • S) := by
    rw [smul_sub, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (s • (u • T))]
    exact he'.symm.trans ((smul_comm u d V).trans hu')
  obtain ⟨Z, hZ⟩ := left_image_of_scalar_lift A s hf hs h
  exact ⟨Z, sub_eq_iff_eq_add.mp hZ⟩

end Matrix
