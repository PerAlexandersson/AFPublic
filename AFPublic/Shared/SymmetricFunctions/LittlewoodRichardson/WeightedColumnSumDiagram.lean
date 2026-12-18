/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ColumnSumDiagram
import Mathlib.Tactic
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns

/-! # Nonnegative column sums and explicit rectangle complements -/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

namespace YoungDiagram

/-- Add `delta j` columns of height `rank j`, truncated to the first `m` rows. -/
def weightedColumnSumDiagram (rank delta : ℕ → ℕ) (m n : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin m ↦ ∑ j ∈ Finset.range n, if i.val < rank j then delta j else 0)
    (by
      intro i j hij
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> simp_all; lia)

/-- Every row is the corresponding finite sum of nonnegative column indicators. -/
theorem rowLen_weightedColumnSumDiagram (rank delta : ℕ → ℕ) (m n i : ℕ)
    (hr : ∀ j, j < n → rank j ≤ m) :
    (weightedColumnSumDiagram rank delta m n).rowLen i =
      ∑ j ∈ Finset.range n, if i < rank j then delta j else 0 := by
  by_cases hi : i < m
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [weightedColumnSumDiagram, rowLen_ofRowLensFin_eq_zero_of_le _ _ (by lia)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have := hr j (Finset.mem_range.mp hj)
    simp only [show ¬i < rank j by lia, ite_false]

/-- A common height bound bounds the height of the sum of columns. -/
theorem colLen_weightedColumnSumDiagram_le (rank delta : ℕ → ℕ) (m n r : ℕ)
    (hr : ∀ j, j < n → rank j ≤ r) :
    (weightedColumnSumDiagram rank delta m n).colLen 0 ≤ r := by
  by_cases hmr : m ≤ r
  · exact (colLen_zero_ofRowLensFin_le _ _).trans hmr
  · apply colLen_le_of_rowLen_eq_zero
    rw [weightedColumnSumDiagram, show r = (⟨r, by lia⟩ : Fin m).val from rfl,
      rowLen_ofRowLensFin]
    apply Finset.sum_eq_zero
    intro j hj
    have := hr j (Finset.mem_range.mp hj)
    simp only [show ¬r < rank j by lia, ite_false]

/-- No row can exceed the total number of columns added. -/
theorem rowLen_weightedColumnSumDiagram_le (rank delta : ℕ → ℕ) (m n i : ℕ)
    (hr : ∀ j, j < n → rank j ≤ m) :
    (weightedColumnSumDiagram rank delta m n).rowLen i ≤ ∑ j ∈ Finset.range n, delta j := by
  rw [rowLen_weightedColumnSumDiagram _ _ _ _ _ hr]
  exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> lia

/-- The nonnegative column sums supply a complete arm certificate. -/
def weightedColumnSumArmCertificate (rank delta : ℕ → ℕ) (m W : ℕ)
    (hr : ∀ j, j < W → rank j ≤ m)
    (hmono : ∀ i j, i ≤ j → j ≤ W → rank i ≤ rank j) :
    ArmShapeCertificate rank (fun j ↦ (delta j : ℤ)) W where
  shape := weightedColumnSumDiagram rank delta m
  initial := by
    apply rowLen_injective
    funext i
    simp only [rowLen_weightedColumnSumDiagram rank delta m 0 i (by lia),
      Finset.range_zero, Finset.sum_empty, rowLen_bot]
  source_bound j hj := colLen_weightedColumnSumDiagram_le rank delta m (j + 1) (rank j)
    (fun t ht ↦ hmono t j (by lia) hj.le)
  target_bound j hj := colLen_weightedColumnSumDiagram_le rank delta m (j + 1) (rank (j + 1))
    (fun t ht ↦ hmono t (j + 1) (by lia) (by lia))
  local_weight j hj i hi := by
    rw [rowLen_weightedColumnSumDiagram rank delta m (j + 1) i (fun t ht ↦ hr t (by lia)),
      rowLen_weightedColumnSumDiagram rank delta m j i (fun t ht ↦ hr t (by lia)),
      Finset.sum_range_succ, ite_eq_left hi, Nat.cast_add]

/-- The explicit rectangle-complement diagram, with nonnegative row lengths. -/
def rectangleComplement (m L : ℕ) (D : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin m ↦ L - D.rowLen i.rev.val)
    (fun _ _ hij ↦ Nat.sub_le_sub_left (D.rowLen_anti _ _ (Fin.rev_le_rev.mpr hij)) L)

/-- The explicit complement is valid even in rank zero or a rectangle of width zero. -/
theorem rectangleComplementCertificate (m L : ℕ) (D : YoungDiagram)
    (hD : D.colLen 0 ≤ m) (hL : D.rowLen 0 ≤ L) :
    ComplementCertificate m (L : ℤ) D (rectangleComplement m L D) where
  left_bound := hD
  right_bound := colLen_zero_ofRowLensFin_le _ _
  row_eq i hi := by
    let q : Fin m := ⟨i, hi⟩
    have hr : q.rev.val = m - 1 - i := by rw [Fin.val_rev]; dsimp only [q]; lia
    have hb : D.rowLen q.rev.val ≤ L := (D.rowLen_anti _ _ (Nat.zero_le _)).trans hL
    change ((rectangleComplement m L D).rowLen q.val : ℤ) = _
    have hrow : (rectangleComplement m L D).rowLen q.val = L - D.rowLen q.rev.val :=
      rowLen_ofRowLensFin _ _ q
    rw [hrow, Nat.cast_sub hb, hr]

end YoungDiagram
