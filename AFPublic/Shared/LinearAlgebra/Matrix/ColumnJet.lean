/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! # Column jets of a rank-one adjugate -/

public section

namespace Matrix

variable {k I : Type*} [Field k]

/-- In the derivative of a rank-one factorization, the term sharing the
original column solves the two equations for the column jet. -/
theorem columnJet_equations [Fintype I] (A J B D : Matrix I I k) (w v l m : I → k)
    (hw : w ≠ 0) (hl : l ≠ 0)
    (hB : B = vecMulVec w l) (hD : D = vecMulVec v l + vecMulVec w m)
    (ha : A * B = 0) (hb : B * A = 0) (hd : D * A + B * J = 0) :
    A * vecMulVec w m = 0 ∧ B * J + vecMulVec w m * A = 0 := by
  have haw : A *ᵥ w = 0 := by
    rw [hB, mul_vecMulVec, vecMulVec_eq_zero] at ha
    exact ha.resolve_right hl
  have hla : l ᵥ* A = 0 := by
    rw [hB, vecMulVec_mul, vecMulVec_eq_zero] at hb
    exact hb.resolve_left hw
  refine ⟨by rw [mul_vecMulVec, haw, zero_vecMulVec], ?_⟩
  rw [hD, Matrix.add_mul, vecMulVec_mul v l A, hla, vecMulVec_zero, zero_add] at hd
  exact (add_comm _ _).trans hd

/-- Rescaling the column and its derivative by the same nonzero scalar
leaves the matrix of the column jet unchanged. -/
theorem columnJet_rescale {B D : Matrix I I k} {w v l m w' v' l' m' : I → k} {c : k}
    (hc : c ≠ 0) (hw' : w' = c • w) (hv' : v' = c • v)
    (hB : B = vecMulVec w l) (hD : D = vecMulVec v l + vecMulVec w m)
    (hB' : B = vecMulVec w' l') (hD' : D = vecMulVec v' l' + vecMulVec w' m') :
    vecMulVec w m = vecMulVec w' m' := by
  by_cases hw : w = 0
  · simp [hw, hw']
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have he : vecMulVec w (c • l') = vecMulVec w l := by
    rw [vecMulVec_smul, ← smul_vecMulVec, ← hw', ← hB', hB]
  have hl : l' = c⁻¹ • l := (eq_inv_smul_iff₀ hc).mpr (by
    funext j
    exact mul_left_cancel₀ hi (congrArg (fun M : Matrix I I k ↦ M i j) he))
  have hv : vecMulVec v l = vecMulVec v' l' := by
    rw [hv', hl, smul_vecMulVec, vecMulVec_smul, smul_inv_smul₀ hc]
  have hd := hD.symm.trans hD'
  rw [← hv] at hd
  exact add_left_cancel hd

end Matrix
