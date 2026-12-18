/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.CutSet
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Rounding multiples in a system of integral inequalities

Two multiples in the same box of fractional parts give a bounded positive
multiple close to an integral vector. We make the error in each inequality
less than half a unit. See `prop:compression` and `lem:subtract` in the LR guide.
-/

public section

namespace LatticeCount

variable {d : ℕ}

/-- Simultaneous approximation with an explicit bound on the denominator. -/
theorem exists_close_multiple (x : Fin d → ℚ) (M : ℕ) (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℚ) * x i - z i| < 1 / M := by
  let box (t : ℚ) : Fin M := ⟨⌊(M : ℚ) * Int.fract t⌋₊, by
    refine (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).mpr ?_
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one t)⟩
  have close (s t : ℚ) (h : box s = box t) : |Int.fract s - Int.fract t| < 1 / M := by
    have le (u : ℚ) : ((box u).val : ℚ) ≤ M * Int.fract u :=
      Nat.floor_le (mul_nonneg (by positivity) (Int.fract_nonneg _))
    have lt (u : ℚ) : M * Int.fract u < ((box u).val : ℚ) + 1 :=
      Nat.lt_floor_add_one _
    have hs := le s
    have hs' := lt s
    rw [h] at hs hs'
    rw [abs_lt]
    constructor
    · rw [neg_lt, lt_div_iff₀ (by positivity)]
      linarith [lt t]
    · rw [lt_div_iff₀ (by positivity)]
      linarith [le t]
  let f (n : Fin (M ^ d + 1)) (i : Fin d) := box (n.val * x i)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp)
  wlog h : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hab)
  refine ⟨a.val - b.val, Nat.sub_pos_of_lt h, by lia,
    fun i ↦ ⌊a.val * x i⌋ - ⌊b.val * x i⌋, fun i ↦ ?_⟩
  have hc := close (a.val * x i) (b.val * x i) (congrFun he i)
  rw [Nat.cast_sub (show b.val ≤ a.val from h.le), Int.cast_sub]
  rw [Int.fract, Int.fract] at hc
  convert hc using 2
  ring

/-- A single integral vector approximates the chosen multiple to within half
a unit on every integral linear form with coefficients bounded by `L`. -/
theorem exists_rounding (x : Fin d → ℚ) (L : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (2 * d * L + 1) ^ d ∧ ∃ z : Fin d → ℤ,
      (∀ i, |(q : ℚ) * x i - z i| < 1) ∧
      ∀ a : Fin d → ℤ, (∀ i, |a i| ≤ (L : ℤ)) →
        |(q : ℚ) * (∑ i, (a i : ℚ) * x i) - ↑(∑ i, a i * z i)| < 1 / 2 := by
  let M := 2 * d * L + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨q, hq, hbound, z, hz⟩ := exists_close_multiple x M hM
  refine ⟨q, hq, hbound, z, fun i ↦ (hz i).trans_le ?_, fun a ha ↦ ?_⟩
  · exact div_le_self (by norm_num) (by exact_mod_cast hM)
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ ≤ ∑ _ : Fin d, (L : ℚ) * (1 / M) := by
      apply Finset.sum_le_sum
      intro i _
      rw [show (q : ℚ) * (a i * x i) - a i * z i = a i * (q * x i - z i) by ring,
        abs_mul]
      exact mul_le_mul (by exact_mod_cast ha i) (hz i).le (abs_nonneg _) (by positivity)
    _ < 1 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
      dsimp [M]
      push_cast
      linarith

end LatticeCount
