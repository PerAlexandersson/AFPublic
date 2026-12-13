/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module


public import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Notation


/-!
# Lattice paths by their east-step heights

A path from `(x0, y0)` to `(x1, y1)` with unit east steps `(x, y) → (x + 1, y)` and unit north
steps `(x, y) → (x, y + 1)` is determined by the list `L` of the heights of its east steps, in
order (`LatticePath.LPath`).  The list is weakly increasing, has `x1 - x0` entries, and all
entries lie between `y0` and `y1` (`LatticePath.LPath.Valid`).  In column `x` the path occupies
the heights from `lo x` to `hi x` (`LatticePath.LPath.Mem`).
-/

@[expose] public section

namespace LatticePath

/-- A lattice path from `(x0, y0)` to `(x1, y1)`, encoded by the heights `L` of its east
steps. -/
structure LPath where
  x0 : ℕ
  y0 : ℕ
  x1 : ℕ
  y1 : ℕ
  L : List ℕ

namespace LPath

/-- The east-step heights are weakly increasing, between `y0` and `y1`, and there are
`x1 - x0` of them. -/
def Valid (P : LPath) : Prop :=
  P.x0 ≤ P.x1 ∧ P.y0 ≤ P.y1 ∧ P.L.length = P.x1 - P.x0 ∧ P.L.Pairwise (· ≤ ·) ∧
    ∀ y ∈ P.L, P.y0 ≤ y ∧ y ≤ P.y1

/-- The lowest height of the path in column `x`. -/
def lo (P : LPath) (x : ℕ) : ℕ := if x = P.x0 then P.y0 else P.L.getD (x - P.x0 - 1) 0

/-- The highest height of the path in column `x`. -/
def hi (P : LPath) (x : ℕ) : ℕ := if x = P.x1 then P.y1 else P.L.getD (x - P.x0) 0

/-- The lattice point `(x, y)` lies on the path. -/
def Mem (P : LPath) (x y : ℕ) : Prop := P.x0 ≤ x ∧ x ≤ P.x1 ∧ P.lo x ≤ y ∧ y ≤ P.hi x

/-- The two paths share no lattice point. -/
def Disj (P Q : LPath) : Prop := ∀ x y, ¬ (P.Mem x y ∧ Q.Mem x y)

theorem mem_single (x0 y0 x y : ℕ) : (⟨x0, y0, x0, y0, []⟩ : LPath).Mem x y ↔ x = x0 ∧ y = y0 := by
  simp only [Mem, lo, hi]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hx : x = x0 := le_antisymm h2 h1
    subst hx
    simp only [↓reduceIte] at h3 h4
    exact ⟨rfl, le_antisymm h4 h3⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Appending an east step at the top height. -/
theorem mem_snoc_east (P : LPath) (hP : P.Valid) (x y : ℕ) :
    (⟨P.x0, P.y0, P.x1 + 1, P.y1, P.L ++ [P.y1]⟩ : LPath).Mem x y ↔
      P.Mem x y ∨ (x = P.x1 + 1 ∧ y = P.y1) := by
  obtain ⟨hx, -, hlen, -, -⟩ := hP
  simp only [Mem, lo, hi]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge x (P.x1 + 1) with h | h
    · left
      have hne : x ≠ P.x1 + 1 := by lia
      refine ⟨h1, by lia, ?_, ?_⟩
      · by_cases h0 : x = P.x0
        · simpa [h0] using h3
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h3 ⊢
          rwa [List.getD_append _ _ _ _ (by lia)] at h3
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h4
        by_cases h5 : x = P.x1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)]
          rwa [List.getD_append_right _ _ _ _ (by lia), show x - P.x0 - P.L.length = 0 by lia,
            List.getD_cons_zero] at h4
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)]
          rwa [List.getD_append _ _ _ _ (by lia)] at h4
    · right
      have hx1 : x = P.x1 + 1 := by lia
      subst hx1
      refine ⟨rfl, le_antisymm ?_ ?_⟩
      · simpa using h4
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by lia)),
          List.getD_append_right _ _ _ _ (by lia),
          show P.x1 + 1 - P.x0 - 1 - P.L.length = 0 by lia, List.getD_cons_zero] at h3
        exact h3
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩)
    · refine ⟨h1, by lia, ?_, ?_⟩
      · by_cases h0 : x = P.x0
        · simpa [h0] using h3
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h3 ⊢
          rwa [List.getD_append _ _ _ _ (by lia)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (show x ≠ P.x1 + 1 by lia))]
        by_cases h5 : x = P.x1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)] at h4
          rwa [List.getD_append_right _ _ _ _ (by lia), show x - P.x0 - P.L.length = 0 by lia,
            List.getD_cons_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at h4
          rwa [List.getD_append _ _ _ _ (by lia)]
    · refine ⟨by lia, le_rfl, ?_, by simp⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by lia)), List.getD_append_right _ _ _ _ (by lia),
        show P.x1 + 1 - P.x0 - 1 - P.L.length = 0 by lia, List.getD_cons_zero]

/-- Appending a north step. -/
theorem mem_snoc_north (P : LPath) (hP : P.Valid) (x y : ℕ) :
    (⟨P.x0, P.y0, P.x1, P.y1 + 1, P.L⟩ : LPath).Mem x y ↔
      P.Mem x y ∨ (x = P.x1 ∧ y = P.y1 + 1) := by
  obtain ⟨hx, hy, hlen, -, hL⟩ := hP
  have hlo : P.lo P.x1 ≤ P.y1 := by
    simp only [lo]
    split_ifs with h
    · exact hy
    · rcases Nat.lt_or_ge (P.x1 - P.x0 - 1) P.L.length with hk | hk
      · rw [List.getD_eq_getElem _ _ hk]
        exact (hL _ (List.getElem_mem hk)).2
      · rw [List.getD_eq_default _ _ hk]
        exact Nat.zero_le _
  simp only [Mem] at *
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h5 : x = P.x1
    · subst h5
      simp only [hi, lo, ↓reduceIte] at h3 h4 hlo ⊢
      rcases Nat.lt_or_ge y (P.y1 + 1) with h | h
      · exact Or.inl ⟨h1, le_rfl, h3, by lia⟩
      · exact Or.inr ⟨by simp, by lia⟩
    · left
      simp only [hi, h5, ↓reduceIte] at h4 ⊢
      exact ⟨h1, h2, h3, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩)
    · refine ⟨h1, h2, h3, ?_⟩
      simp only [hi] at h4 ⊢
      split_ifs at h4 ⊢ <;> lia
    · refine ⟨hx, le_rfl, by simp only [lo] at hlo ⊢; lia, by simp [hi]⟩

theorem le_of_mem (P : LPath) (hP : P.Valid) {x y : ℕ} (h : P.Mem x y) : x ≤ P.x1 ∧ y ≤ P.y1 := by
  refine ⟨h.2.1, h.2.2.2.trans ?_⟩
  simp only [hi]
  split_ifs
  · exact le_rfl
  · rcases Nat.lt_or_ge (x - P.x0) P.L.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      exact (hP.2.2.2.2 _ (List.getElem_mem hk)).2
    · rw [List.getD_eq_default _ _ hk]
      exact Nat.zero_le _

end LPath

end LatticePath
