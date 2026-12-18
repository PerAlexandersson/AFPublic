/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Splitting equations obtained from the adjugate

Multiplying by the square presentation and its adjugate converts two
determinant divisibilities into the corresponding matrix splitting.
-/

public section

namespace Matrix

/-- Two determinant divisibilities recover an adjugate lift and a splitting. -/
theorem exists_adjugate_splitting {R I : Type*} [CommRing R] [IsDomain R]
    [Fintype I] [DecidableEq I] (A J K : Matrix I I R) (s : R)
    (hf : A.det ≠ 0) (hl : ∃ V, A * K = A.det • V)
    (hr : ∃ W, s • (A.adjugate * J) + K * A = A.det • W) :
    ∃ V W, A.adjugate * V = K ∧ s • J + V * A = A * W := by
  obtain ⟨V, hV⟩ := hl
  obtain ⟨W, hW⟩ := hr
  have hc : Function.Injective (fun M : Matrix I I R ↦ A.det • M) := by
    intro M N he
    exact Matrix.ext fun i j ↦ mul_left_cancel₀ hf (congrFun (congrFun he i) j)
  have hKV : A.adjugate * V = K := by
    apply hc
    simpa only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] using (congrArg (fun M ↦ A.adjugate * M) hV).symm
  have hAJ : A * (A.adjugate * J) = A.det • J := by
    rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have hKA : A * (K * A) = A.det • (V * A) := by
    rw [← Matrix.mul_assoc, hV, Matrix.smul_mul]
  refine ⟨V, W, hKV, hc ?_⟩
  have he : s • (A.det • J) + A.det • (V * A) = A.det • (A * W) := by
    simpa only [Matrix.mul_add, Matrix.mul_smul, hAJ, hKA] using
      congrArg (fun M ↦ A * M) hW
  change A.det • (s • J + V * A) = A.det • (A * W)
  rw [smul_add]
  simpa only [smul_comm s A.det] using he

end Matrix
