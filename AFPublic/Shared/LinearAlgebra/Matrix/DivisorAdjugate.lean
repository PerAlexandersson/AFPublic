/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Prime.Defs
import AFPublic.Shared.LinearAlgebra.Matrix.FractionLift

/-! # The adjugate at an irreducible determinantal divisor -/

public section

namespace Matrix

/-- The adjugate survives reduction at the irreducible determinant. -/
theorem map_adjugate_ne_zero_of_irreducible {R F I : Type*}
    [CommRing R] [IsDomain R] [Field F] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (hf : Irreducible A.det) (φ : R →+* F)
    (hker : ∀ r, φ r = 0 ↔ A.det ∣ r) : (A.map φ).adjugate ≠ 0 := by
  intro h
  have ha : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
  rw [h] at ha
  obtain ⟨W, hW⟩ := exists_smul_of_map_zero φ A.det hker A.adjugate ha
  have he : A.det • (A * W) = A.det • (1 : Matrix I I R) := by
    rw [← Matrix.mul_smul, ← hW, mul_adjugate]
  have hunit : A * W = 1 :=
    Matrix.ext fun i j ↦ mul_left_cancel₀ hf.ne_zero (congrFun (congrFun he i) j)
  have hd := congrArg (fun M : Matrix I I R ↦ M.det) hunit
  exact hf.not_isUnit (isUnit_iff_exists_inv.mpr
    ⟨W.det, by simpa only [det_mul, det_one] using hd⟩)

end Matrix
