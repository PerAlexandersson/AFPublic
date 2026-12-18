/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GraphBounds
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace

/-! # Summing Euler identities of stable factors -/

public section

namespace Quiver.RepSpace.Reduction

open Finset

variable {Q I : Type*} [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [Fintype I]

theorem eulerForm_sum_left (u : I → Q → ℤ) (e : Q → ℤ) :
    eulerForm Q (fun v ↦ ∑ i, u i v) e = ∑ i, eulerForm Q (u i) e := by
  simp only [eulerForm, sum_mul, mul_sum, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
  · exact sum_comm_cycle

theorem eulerForm_sum_right (d : Q → ℤ) (u : I → Q → ℤ) :
    eulerForm Q d (fun v ↦ ∑ i, u i v) = ∑ i, eulerForm Q d (u i) := by
  simp only [eulerForm, mul_sum, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
  · exact sum_comm_cycle

theorem eulerForm_mul_left (c : ℤ) (d e : Q → ℤ) :
    eulerForm Q (fun v ↦ c * d v) e = c * eulerForm Q d e := by
  simp [eulerForm, mul_sub, mul_sum, mul_left_comm, mul_assoc]

theorem eulerForm_mul_right (c : ℤ) (d e : Q → ℤ) :
    eulerForm Q d (fun v ↦ c * e v) = c * eulerForm Q d e := by
  simp [eulerForm, mul_sub, mul_sum, mul_left_comm]

/-- The diagonal Hom matrix is the only stable-object input to this calculation. -/
theorem eulerForm_weighted_sum [DecidableEq I] (u : I → Q → ℤ)
    (h : I → I → ℤ) (m : I → ℤ)
    (he : ∀ i j, eulerForm Q (u i) (u j) = (if i = j then 1 else 0) - h i j) :
    eulerForm Q (fun v ↦ ∑ i, m i * u i v) (fun v ↦ ∑ i, m i * u i v) =
      localEuler h m := by
  rw [eulerForm_sum_left]
  simp_rw [eulerForm_sum_right, eulerForm_mul_left, eulerForm_mul_right, he]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]
  unfold localEuler
  congr 1
  · apply sum_congr rfl; intro i _; ring
  · apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring

/-- The stable-factor Euler identities give `g₀ = 1 - q(b₀)`. -/
theorem oneCopy_cycleDimension [DecidableEq I] (u : I → Q → ℤ)
    (h : I → I → ℤ)
    (he : ∀ i j, eulerForm Q (u i) (u j) = (if i = j then 1 else 0) - h i j) :
    cycleDimension h = 1 - eulerForm Q (fun v ↦ ∑ i, u i v) (fun v ↦ ∑ i, u i v) := by
  rw [eulerForm_sum_left]
  simp_rw [eulerForm_sum_right]
  exact cycleDimension_eq_one_sub_euler _ h he

end Quiver.RepSpace.Reduction
