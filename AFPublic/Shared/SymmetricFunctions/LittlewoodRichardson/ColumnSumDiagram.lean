/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import Mathlib.Tactic

/-!
# Diagrams obtained by adding columns

## Main declarations

* `YoungDiagram.columnSumDiagram`: the diagram with the prescribed finite list of columns.
* `YoungDiagram.rowLen_columnSumDiagram`: its rows count columns containing that row.
* `YoungDiagram.columnSumArmCertificate`: increasing ranks and character one give a certificate.

Source: companion `prelim-the-three-arm-calculation`, revision `6b849680`, the
standard-pair specialization of the signed column formula.
-/

@[expose] public section

namespace YoungDiagram

/-- The row counts obtained by adding `n` columns, truncated to `m` rows. -/
def columnSumDiagram (rank : ℕ → ℕ) (m n : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin m ↦ ∑ j ∈ Finset.range n, if i.val < rank j then 1 else 0)
    (by
      intro i j hij
      exact Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp_all; lia)

/-- The exact row count when all the columns fit the ambient rank. -/
theorem rowLen_columnSumDiagram (rank : ℕ → ℕ) (m n i : ℕ)
    (hr : ∀ j, j < n → rank j ≤ m) :
    (columnSumDiagram rank m n).rowLen i =
      ∑ j ∈ Finset.range n, if i < rank j then 1 else 0 := by
  by_cases hi : i < m
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [columnSumDiagram, rowLen_ofRowLensFin_eq_zero_of_le _ _ (by lia)]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have := hr j (Finset.mem_range.mp hj)
      simp only [show ¬i < rank j by lia, ite_false]).symm

/-- A row of length zero bounds the number of nonempty rows. -/
theorem colLen_le_of_rowLen_eq_zero {D : YoungDiagram} {r : ℕ} (h : D.rowLen r = 0) :
    D.colLen 0 ≤ r := by
  by_contra! hr
  have hm := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hr)
  lia

/-- The height of the sum is bounded by any common column-height bound. -/
theorem colLen_columnSumDiagram_le (rank : ℕ → ℕ) (m n r : ℕ)
    (hr : ∀ j, j < n → rank j ≤ r) :
    (columnSumDiagram rank m n).colLen 0 ≤ r := by
  by_cases hmr : m ≤ r
  · exact (colLen_zero_ofRowLensFin_le _ _).trans hmr
  · apply colLen_le_of_rowLen_eq_zero
    rw [columnSumDiagram, show r = (⟨r, by lia⟩ : Fin m).val from rfl,
      rowLen_ofRowLensFin]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have := hr j (Finset.mem_range.mp hj)
      simp only [show ¬r < rank j by lia, ite_false]

/-- Increasing column heights along an arm produce its local shape certificate. -/
def columnSumArmCertificate (rank : ℕ → ℕ) (weight : ℕ → ℤ) (m W : ℕ)
    (hr : ∀ j, j < W → rank j ≤ m)
    (hmono : ∀ i j, i ≤ j → j ≤ W → rank i ≤ rank j)
    (hw : ∀ j, j < W → weight j = 1) : ArmShapeCertificate rank weight W where
  shape := columnSumDiagram rank m
  initial := by
    apply rowLen_injective
    funext i
    simp only [rowLen_columnSumDiagram rank m 0 i (by lia), Finset.range_zero,
      Finset.sum_empty, rowLen_bot]
  source_bound j hj := colLen_columnSumDiagram_le rank m (j + 1) (rank j)
    (fun t ht ↦ hmono t j (by lia) hj.le)
  target_bound j hj := colLen_columnSumDiagram_le rank m (j + 1) (rank (j + 1))
    (fun t ht ↦ hmono t (j + 1) (by lia) (by lia))
  local_weight j hj i hi := by
    rw [rowLen_columnSumDiagram rank m (j + 1) i (fun t ht ↦ hr t (by lia)),
      rowLen_columnSumDiagram rank m j i (fun t ht ↦ hr t (by lia)),
      Finset.sum_range_succ, ite_eq_left hi, hw j hj, Nat.cast_add, Nat.cast_one]

/-- Counting columns meeting a row recovers its length. -/
theorem sum_columnIndicators (D : YoungDiagram) (W i : ℕ) (hW : D.rowLen 0 ≤ W) :
    (∑ j ∈ Finset.range W, if i < D.colLen j then 1 else 0) = D.rowLen i := by
  have he (j : ℕ) : i < D.colLen j ↔ j < D.rowLen i :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : (Finset.range W).filter (fun j ↦ j < D.rowLen i) = Finset.range (D.rowLen i) := by
    ext j
    have := (D.rowLen_anti 0 i (Nat.zero_le _)).trans hW
    simp only [Finset.mem_filter, Finset.mem_range]
    lia
  rw [hf]
  simp

/-- Reversing the finite list of columns does not change the row counts. -/
theorem sum_reverse_columnIndicators (D : YoungDiagram) (W i : ℕ) (hW : D.rowLen 0 ≤ W) :
    (∑ j ∈ Finset.range W, if i < D.colLen (W - 1 - j) then 1 else 0) = D.rowLen i := by
  rw [← sum_columnIndicators D W i hW, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun j ↦ by
    change (if i < D.colLen (W - 1 - j.val) then 1 else 0) =
      if i < D.colLen (W - (j.val + 1)) then 1 else 0
    rw [Nat.sub_sub, Nat.add_comm])

/-- The complementary column heights give the rotated rectangular complement. -/
theorem sum_complement_columnIndicators (D : YoungDiagram) (m W i : ℕ)
    (hi : i < m) :
    (∑ j ∈ Finset.range W, if i < m - D.colLen j then 1 else 0) =
      W - D.rowLen (m - 1 - i) := by
  have he (j : ℕ) : i < m - D.colLen j ↔ D.rowLen (m - 1 - i) ≤ j := by
    have hm : m - 1 - i < D.colLen j ↔ j < D.rowLen (m - 1 - i) :=
      mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
    lia
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : (Finset.range W).filter (fun j ↦ D.rowLen (m - 1 - i) ≤ j) =
      Finset.Ico (D.rowLen (m - 1 - i)) W := by
    grind
  rw [hf]
  simp

end YoungDiagram
