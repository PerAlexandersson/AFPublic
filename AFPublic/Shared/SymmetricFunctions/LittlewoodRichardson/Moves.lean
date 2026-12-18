/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for Littlewood–Richardson moves

Each defining inequality of an LR polytope changes by at most two under an LR move
in its direction space. The equality rows vanish on that direction space.

## Main declarations

* `SkewGT.abs_sum_A_mul_le_two`: the uniform row bound for an LR move.
-/

public section

open Finset
open scoped Pointwise

namespace SkewGT

variable {m r : ℕ}

private theorem linForm_eq_zero_of_constant {M : Type*} [Fintype M]
    {s : Set (M → ℚ)} (v : M → ℤ) {b : ℚ}
    (hconst : ∀ x ∈ s, RationalPolytope.linForm x v = b)
    {c : M → ℚ} (hmem : c ∈ vectorSpan ℚ s) :
    RationalPolytope.linForm c v = 0 := by
  let f : (M → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => RationalPolytope.linForm x v
      map_add' := by
        intro x y
        simp [RationalPolytope.linForm_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intro a x
        simp [RationalPolytope.linForm_apply, smul_eq_mul, mul_left_comm, mul_sum] }
  have hspan : vectorSpan ℚ s ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0
    rw [map_sub]
    change RationalPolytope.linForm x v - RationalPolytope.linForm y v = 0
    rw [hconst x hx, hconst y hy, sub_self]
  exact hspan hmem

private theorem abs_linForm_lrRow_le_two {outer inner : Fin r → ℤ} {μ : Fin m → ℤ}
    {c : Fin (m + 1) × Fin r → ℤ} (hc : IsLRStep c)
    (hmem : (fun γ => (c γ : ℚ)) ∈ vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet)
    (k : LRIneq m r) :
    |RationalPolytope.linForm (fun γ => (c γ : ℚ)) (lrRow k)| ≤ 2 := by
  have hcoord (γ : Fin (m + 1) × Fin r) : |(c γ : ℚ)| ≤ 1 := by
    exact_mod_cast hc.1 γ
  have hdiag (a : Fin m) (t : Fin r) : |(diagDiff c a t : ℚ)| ≤ 1 := by
    exact_mod_cast hc.2 a t
  rcases k with (⟨i, j⟩ | ⟨i, j, j'⟩) |
    ⟨i, i', t⟩ | ⟨s, i⟩ | ⟨s, j⟩ | ⟨s, j⟩
  · simp only [lrRow, map_sub, RationalPolytope.linForm_single]
    exact (abs_sub _ _).trans (by linarith [hcoord (i.castSucc, j), hcoord (i.succ, j)])
  · simp only [lrRow]
    split_ifs
    · simp only [map_sub, RationalPolytope.linForm_single]
      exact (abs_sub _ _).trans
        (by linarith [hcoord (i.succ, j'), hcoord (i.castSucc, j)])
    · simp
  · simp only [lrRow]
    split_ifs with h
    · have hij : i'.castSucc = i.succ := Fin.ext h
      have heq : RationalPolytope.linForm (fun γ => (c γ : ℚ))
          (∑ j ∈ Iic t, rowCountVec i' j - ∑ j ∈ Iio t, rowCountVec i j) =
          (diagDiff c i' t : ℚ) - (diagDiff c i t : ℚ) := by
        simp only [map_sub, map_sum, linForm_rowCountVec, rowCount, diagDiff,
          Int.cast_sub, Int.cast_sum, sum_sub_distrib, hij]
        ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith [hdiag i' t, hdiag i t])
    · simp
  · have hzero : RationalPolytope.linForm (fun γ => (c γ : ℚ))
        (∑ j, rowCountVec i j) = 0 := by
      apply linForm_eq_zero_of_constant (b := (μ i : ℚ)) _ _ hmem
      intro x hx
      rw [toSet_lrRationalPolytope] at hx
      simpa only [map_sum, linForm_rowCountVec, rowCount, content] using
        congrFun hx.2.1 i
    simp only [lrRow, map_zsmul, hzero, smul_zero, abs_zero]
    norm_num
  · have hzero : RationalPolytope.linForm (fun γ => (c γ : ℚ))
        (Pi.single (0, j) 1) = 0 := by
      apply linForm_eq_zero_of_constant (b := (inner j : ℚ)) _ _ hmem
      intro x hx
      rw [toSet_lrRationalPolytope] at hx
      simpa only [RationalPolytope.linForm_single] using hx.1.zero_level j
    simp only [lrRow, map_zsmul, hzero, smul_zero, abs_zero]
    norm_num
  · have hzero : RationalPolytope.linForm (fun γ => (c γ : ℚ))
        (Pi.single (Fin.last m, j) 1) = 0 := by
      apply linForm_eq_zero_of_constant (b := (outer j : ℚ)) _ _ hmem
      intro x hx
      rw [toSet_lrRationalPolytope] at hx
      simpa only [RationalPolytope.linForm_single] using hx.1.last_level j
    simp only [lrRow, map_zsmul, hzero, smul_zero, abs_zero]
    norm_num

/-- Every defining row pairs with an LR move in the direction space within `[-2, 2]`. -/
theorem abs_sum_A_mul_le_two {outer inner : Fin r → ℤ} {μ : Fin m → ℤ}
    {c : Fin (m + 1) × Fin r → ℤ} (hc : IsLRStep c)
    (hmem : (fun γ => (c γ : ℚ)) ∈ vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet)
    (k : Fin (lrRationalPolytope outer inner μ).m) :
    |∑ γ, (lrRationalPolytope outer inner μ).A k γ * c γ| ≤ 2 := by
  have h := abs_linForm_lrRow_le_two hc hmem
    ((Fintype.equivFin (LRIneq m r)).symm k)
  change |∑ γ, lrRow ((Fintype.equivFin (LRIneq m r)).symm k) γ * c γ| ≤ 2
  simp only [RationalPolytope.linForm_apply] at h
  exact_mod_cast h

end SkewGT
