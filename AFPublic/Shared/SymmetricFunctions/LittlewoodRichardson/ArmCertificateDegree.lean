/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import Mathlib.Tactic

/-! # The arrow degrees forced by a finite arm certificate -/

@[expose] public section

namespace YoungDiagram.ArmShapeCertificate

variable {rank : ℕ → ℕ} {weight : ℕ → ℤ} {W : ℕ}

/-- The arrow-shape size changes by rank times the signed character. -/
theorem card_step (C : ArmShapeCertificate rank weight W) {j : ℕ} (hj : j < W) :
    ((C.shape (j + 1)).card : ℤ) = (C.shape j).card + (rank j : ℤ) * weight j := by
  rw [card_eq_sum_range_rowLen _ (C.source_bound j hj),
    card_eq_sum_range_rowLen _ (C.incoming_bound hj.le)]
  simp only [Nat.cast_sum]
  calc
    _ = ∑ i ∈ Finset.range (rank j), ((C.shape j).rowLen i + weight j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact C.local_weight j hj i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A valid certificate supplies nonnegative finite degrees at every arrow. -/
theorem card_eq (C : ArmShapeCertificate rank weight W) {n : ℕ} (hn : n ≤ W) :
    ((C.shape n).card : ℤ) = ∑ j ∈ Finset.range n, (rank j : ℤ) * weight j := by
  induction n with
  | zero => simp [C.initial]
  | succ n ih => rw [C.card_step (by lia), ih (by lia), Finset.sum_range_succ]

end YoungDiagram.ArmShapeCertificate
