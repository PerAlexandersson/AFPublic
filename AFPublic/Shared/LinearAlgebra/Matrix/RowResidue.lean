/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import all AFPublic.Shared.LinearAlgebra.Matrix.AdjugatePairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The row derivative of a rank-one adjugate -/

public section

namespace Matrix

variable {F I : Type*} [Field F] [Fintype I]

/-- Factor the adjugate using the chosen nonzero column. -/
theorem adjugate_row [DecidableEq I] (A : Matrix I I F) (ha : A.det = 0)
    (j : I) (hj : A.adjugate.col j ≠ 0) :
    ∃ l : I → F, A.adjugate = vecMulVec (A.adjugate.col j) l := by
  obtain ⟨w, l, hb⟩ := adjugate_outer_product A ha (fun h ↦ hj (by rw [h]; rfl))
  have hn : l j ≠ 0 := fun h ↦ hj (by
    rw [hb]
    ext i
    change w i * l j = 0
    rw [h, mul_zero])
  refine ⟨fun i ↦ l i / l j, ?_⟩
  rw [hb]
  ext i k
  change w i * l k = w i * l j * (l k / l j)
  field_simp

/-- Differentiate the row equation directly in the divisor field. Subtracting
a multiple of the row has no effect on either residue equation. -/
theorem row_residue [DecidableEq I] (A : Matrix I I F) (ha : A.det = 0)
    (w l : I → F) (hw : w ≠ 0) (hl : l ≠ 0) (hb : A.adjugate = vecMulVec w l)
    (δ : Derivation ℤ F F) (t : F) :
    let M := vecMulVec w (fun i ↦ δ (l i) - t * l i)
    A * M = 0 ∧ A.adjugate * A.map δ + M * A = 0 := by
  have h := mul_adjugate A
  have k := adjugate_mul A
  rw [ha, zero_smul, hb, mul_vecMulVec, vecMulVec_eq_zero] at h
  rw [ha, zero_smul, hb, vecMulVec_mul, vecMulVec_eq_zero] at k
  have hz := k.resolve_left hw
  refine ⟨by rw [mul_vecMulVec, h.resolve_right hl, zero_vecMulVec], ?_⟩
  rw [hb, vecMulVec_mul, vecMulVec_mul]
  ext i j
  have he : ∑ k, l k * A k j = 0 := congrFun hz j
  have hd := congrArg δ he
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at hd
  simp only [Matrix.add_apply, vecMulVec_apply, vecMul, dotProduct, Matrix.map_apply,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, he, mul_zero, sub_zero]
  rw [← mul_add, Finset.sum_congr rfl
    (fun k _ ↦ mul_comm (δ (l k)) (A k j)), hd, mul_zero]
  rfl

/-- For the descent in local-theorem-1 only the original entries must be
in the conductor. The derivatives need only belong to the base ring. -/
theorem row_residue_mem (R : Subring F) (w l : I → F) (δ : Derivation ℤ F F)
    (c t : F) (hc : c ≠ 0) (hw : ∀ i, IsIntegral R (c * w i))
    (hr : ∃ r : I → F, (∀ i, IsIntegral R (r i)) ∧ ∑ i, r i * (c * w i) = 1)
    (hs : ∀ x : F, IsIntegral R x → IsIntegral R (δ x))
    (ht : IsIntegral R (δ c / c - t))
    (hb : ∀ i j z, IsIntegral R z → z * (w i * l j) ∈ R)
    (hd : ∀ i j, δ (w i * l j) ∈ R) (i j : I) :
    w i * (δ (l j) - t * l j) ∈ R := by
  obtain ⟨r, hr, hsum⟩ := hr
  let v := δ (c * w i) - (δ c / c - t) * (c * w i)
  have hv : IsIntegral R v := (hs _ (hw i)).sub (ht.mul (hw i))
  have h : ∑ k, v * r k * (w k * l j) ∈ R :=
    R.sum_mem fun k _ ↦ hb k j _ (hv.mul (hr k))
  convert R.sub_mem (hd i j) h using 1
  calc
    _ = δ (w i * l j) - (δ (w i) + t * w i) * l j := by
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by
      congr 1
      conv_lhs => rw [← one_mul ((δ (w i) + t * w i) * l j), ← hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [v]
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring

end Matrix
