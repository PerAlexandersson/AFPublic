/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Divisibility.Units

/-! # Cancellation of a scalar lift in a matrix presentation -/

public section

namespace Matrix

variable {R I J : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  [Fintype I] [DecidableEq I]

/-- Multiplication by a scalar relatively prime to the determinant reflects
membership in the matrix image. -/
theorem left_image_of_scalar_lift (A : Matrix I I R) (c : R)
    (hA : A.det ≠ 0) (hc : IsRelPrime A.det c)
    {V S : Matrix I J R} (h : c • V = A * S) :
    ∃ T : Matrix I J R, V = A * T := by
  have he : c • (A.adjugate * V) = A.det • S := by
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul] using congrArg (fun Z ↦ A.adjugate * Z) h
  have hdvd (i : I) (j : J) : A.det ∣ (A.adjugate * V) i j :=
    hc.dvd_of_dvd_mul_left ⟨S i j, congrFun (congrFun he i) j⟩
  choose T₀ hT using hdvd
  let T : Matrix I J R := T₀
  have hT' : A.det • T = A.adjugate * V :=
    Matrix.ext fun i j ↦ (hT i j).symm
  have hcanc : A.det • (A * T) = A.det • V := by
    rw [← Matrix.mul_smul, hT', ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul]
  refine ⟨T, Matrix.ext fun i j ↦ ?_⟩
  exact (mul_left_cancel₀ hA (congrFun (congrFun hcanc i) j)).symm

/-- A cleared lift is a boundary when its correction matrix is in the image
modulo the clearing scalar. -/
theorem boundary_of_scalar_lift [Fintype J] (A : Matrix I I R)
    (V D : Matrix I J R) (B : Matrix J J R) (c : R)
    (hA : A.det ≠ 0) (hc : IsRelPrime A.det c)
    (h : ∃ W : Matrix I J R, c • D + V * B = A * W)
    (hv : ∃ S T : Matrix I J R, V = A * S + c • T) :
    ∃ P Q : Matrix I J R, D = A * P + Q * B := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨S, T, hV⟩ := hv
  have he : c • (D + T * B) = A * (W - S * B) := by
    rw [Matrix.mul_sub, eq_sub_iff_add_eq]
    calc
      c • (D + T * B) + A * (S * B) = c • D + (A * S + c • T) * B := by
        rw [smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
        ac_rfl
      _ = A * W := by rw [← hV, hW]
  obtain ⟨P, hP⟩ := left_image_of_scalar_lift A c hA hc he
  refine ⟨P, -T, ?_⟩
  rw [Matrix.neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact hP

end Matrix
