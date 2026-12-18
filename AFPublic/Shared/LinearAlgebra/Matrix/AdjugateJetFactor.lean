/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import all AFPublic.Shared.LinearAlgebra.Matrix.AdjugatePairing
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! # Factorization of an adjugate jet on the determinant divisor -/

public section

namespace Matrix

variable {F I : Type*} [Field F]

private theorem col_vecMulVec_field (w l : I → F) (j : I) :
    (vecMulVec w l).col j = l j • w := by
  funext i
  rw [col_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- At a matrix of corank one, the derivative of the left adjugate equation
expresses the adjugate jet as the sum of two outer products. -/
theorem exists_adjugate_jet_factor [Fintype I] [DecidableEq I] (A J D : Matrix I I F)
    (ha : A.det = 0) (hn : A.adjugate ≠ 0) (hd : A * D + J * A.adjugate = 0) :
    ∃ w v l m : I → F, w ≠ 0 ∧ l ≠ 0 ∧ A.adjugate = vecMulVec w l ∧
      D = vecMulVec v l + vecMulVec w m := by
  obtain ⟨w, l, hB⟩ := adjugate_outer_product A ha hn
  have hw : w ≠ 0 := fun h ↦ hn (by rw [hB, h, zero_vecMulVec])
  have hl : l ≠ 0 := fun h ↦ hn (by rw [hB, h, vecMulVec_zero])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
  have he : A * D = -vecMulVec (J *ᵥ w) l :=
    eq_neg_of_add_eq_zero_left (by simpa only [hB, mul_vecMulVec] using hd)
  let v : I → F := (l j)⁻¹ • D.col j
  have hv : A *ᵥ v = -(J *ᵥ w) := by
    have hc : A *ᵥ D.col j = l j • (-(J *ᵥ w)) := by
      simpa only [col_mul_eq_mulVec_col, col_neg, Pi.neg_apply, col_vecMulVec_field, smul_neg]
        using congrArg (fun M : Matrix I I F ↦ M.col j) he
    dsimp only [v]
    rw [mulVec_smul, hc, inv_smul_smul₀ hj]
  let R := D - vecMulVec v l
  have hR : A * R = 0 := by
    dsimp only [R]
    rw [Matrix.mul_sub, he, mul_vecMulVec, hv, neg_vecMulVec, sub_self]
  have hr (i : I) : ∃ c : F, R.col i = c • w := by
    have hc : R.col i ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ R.col i = 0
      rw [← col_mul_eq_mulVec_col, hR, col_zero, Pi.zero_apply]
    have hcorank := rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero A ha hn
    rw [← range_adjugate_eq_ker_of_corank_one A ha hcorank] at hc
    obtain ⟨x, hx⟩ := hc
    refine ⟨l ⬝ᵥ x, ?_⟩
    rw [← hx, mulVecLin_apply, hB, vecMulVec_mulVec]
    funext j
    exact mul_comm _ _
  choose m hm using hr
  have hm' : R = vecMulVec w m := by
    apply Matrix.ext
    intro i j
    simpa only [col_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_apply, mul_comm (m j)] using
      congrFun (hm j) i
  change D - vecMulVec v l = vecMulVec w m at hm'
  exact ⟨w, v, l, m, hw, hl, hB, (sub_eq_iff_eq_add.mp hm').trans (add_comm _ _)⟩

end Matrix
