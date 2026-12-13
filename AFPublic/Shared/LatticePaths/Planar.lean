/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LatticePaths.Basic
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# Planarity of lattice paths

If `Q` starts strictly left of and weakly above `P`, and ends strictly right of and weakly below
`P`, then the two paths share a lattice point (`LatticePath.LPath.exists_common_point`).

The proofs were found by Aristotle (Harmonic) and ported to Lean 4.35.
-/

public section

namespace LatticePath

namespace LPath

lemma getD_bounds {P : LPath} (hP : P.Valid) {i : ℕ} (hi : i < P.L.length) :
    P.y0 ≤ P.L.getD i 0 ∧ P.L.getD i 0 ≤ P.y1 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hP.2.2.2.2 _ (List.getElem_mem hi)

lemma getD_mono {P : LPath} (hP : P.Valid) {i j : ℕ} (hij : i < j) (hj : j < P.L.length) :
    P.L.getD i 0 ≤ P.L.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.1 hP.2.2.2.1 i j (by lia) hj hij

lemma y0_le_lo {P : LPath} (hP : P.Valid) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x ≤ P.x1) :
    P.y0 ≤ P.lo x := by
  have hl := hP.2.2.1
  unfold lo; split_ifs with h
  · exact le_rfl
  · exact (getD_bounds hP (by lia)).1

lemma hi_le_y1 {P : LPath} (hP : P.Valid) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x ≤ P.x1) :
    P.hi x ≤ P.y1 := by
  have hl := hP.2.2.1
  unfold hi; split_ifs with h
  · exact le_rfl
  · exact (getD_bounds hP (by lia)).2

lemma lo_le_hi {P : LPath} (hP : P.Valid) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x ≤ P.x1) :
    P.lo x ≤ P.hi x := by
  have hl := hP.2.2.1
  by_cases ha : x = P.x0
  · have := y0_le_lo hP h0 h1
    unfold lo hi; rw [ite_eq_left ha]; split_ifs with hb
    · exact hP.2.1
    · exact (getD_bounds hP (by lia)).1
  · by_cases hb : x = P.x1
    · have := hi_le_y1 hP h0 h1
      unfold lo hi; rw [ite_eq_right ha, ite_eq_left hb]
      exact (getD_bounds hP (by lia)).2
    · unfold lo hi; rw [ite_eq_right ha, ite_eq_right hb]
      exact getD_mono hP (by lia) (by lia)

lemma hi_eq_lo_succ (P : LPath) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x < P.x1) :
    P.hi x = P.lo (x + 1) := by
  unfold lo hi
  rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  congr 1; lia

theorem exists_common_point (P Q : LPath) (hP : P.Valid) (hQ : Q.Valid)
    (h1 : Q.x0 < P.x0) (h2 : P.y0 ≤ Q.y0) (h3 : P.x1 < Q.x1) (h4 : Q.y1 ≤ P.y1) :
    ∃ x y, P.Mem x y ∧ Q.Mem x y := by
  have hPx := hP.1
  -- If the intervals in column `x` overlap, we get a common point.
  have key : ∀ x, P.x0 ≤ x → x ≤ P.x1 → P.lo x ≤ Q.hi x → Q.lo x ≤ P.hi x →
      ∃ x y, P.Mem x y ∧ Q.Mem x y := by
    intro x ha hb hc hd
    have e1 := lo_le_hi hP ha hb
    have e2 := lo_le_hi hQ (x := x) (by lia) (by lia)
    exact ⟨x, max (P.lo x) (Q.lo x), ⟨ha, hb, le_max_left _ _, max_le e1 hd⟩,
      ⟨by lia, by lia, le_max_right _ _, max_le hc e2⟩⟩
  have step : ∀ k, P.x0 + k ≤ P.x1 →
      (∃ x y, P.Mem x y ∧ Q.Mem x y) ∨ P.hi (P.x0 + k) < Q.lo (P.x0 + k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.add_zero] at *
      have hc : P.lo P.x0 ≤ Q.hi P.x0 := by
        have a := y0_le_lo hQ (x := P.x0) (by lia) (by lia)
        have b := lo_le_hi hQ (x := P.x0) (by lia) (by lia)
        have : P.lo P.x0 = P.y0 := by simp [lo]
        lia
      by_cases hd : Q.lo P.x0 ≤ P.hi P.x0
      · exact Or.inl (key _ le_rfl hk hc hd)
      · exact Or.inr (by lia)
    | succ k ih =>
      intro hk
      rcases ih (by lia) with h | h
      · exact Or.inl h
      · have e1 := hi_eq_lo_succ P (x := P.x0 + k) (by lia) (by lia)
        have e2 := hi_eq_lo_succ Q (x := P.x0 + k) (by lia) (by lia)
        have e3 := lo_le_hi hQ (x := P.x0 + k) (by lia) (by lia)
        have e4 := lo_le_hi hQ (x := P.x0 + k + 1) (by lia) (by lia)
        have hc : P.lo (P.x0 + (k + 1)) ≤ Q.hi (P.x0 + (k + 1)) := by
          rw [← Nat.add_assoc]; lia
        by_cases hd : Q.lo (P.x0 + (k + 1)) ≤ P.hi (P.x0 + (k + 1))
        · exact Or.inl (key _ (by lia) hk hc hd)
        · exact Or.inr (by lia)
  rcases step (P.x1 - P.x0) (by lia) with h | h
  · exact h
  · exfalso
    have he : P.x0 + (P.x1 - P.x0) = P.x1 := by lia
    rw [he] at h
    have a := hi_le_y1 hQ (x := P.x1) (by lia) (by lia)
    have b := lo_le_hi hQ (x := P.x1) (by lia) (by lia)
    have : P.hi P.x1 = P.y1 := by simp [hi]
    lia

end LPath

end LatticePath
