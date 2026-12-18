/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
import AFPublic.Shared.Combinatorics.TriangularGrid.Basic
import AFPublic.Shared.Combinatorics.TriangularGrid.ClosedWalk
import AFPublic.Shared.Combinatorics.TriangularGrid.Closing
import AFPublic.Shared.Combinatorics.TriangularGrid.Walk
import Mathlib.Tactic

/-!
# Descent for zero-boundary hive variations

We instantiate the finite-state closing theorem with the hive walk. Its winding height
vanishes off the interior, has unit edge differences, preserves flat rhombi, and decreases
the edge norm. This is the hive-preserving part of B–I `pro:connectedness:existscycle`.

## Main declarations

* `TriGrid.exists_move`: a nonzero flat variation admits a norm-decreasing move.
-/

namespace TriGrid

private theorem height_zero_boundary {n : ℕ} (c : ClosedWalk)
    (hc : ∀ D ∈ c.darts, D.p ∈ Tri n ∧ D.p + u D.k ∈ Tri n ∧
      (D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n)) :
    ∀ v, v ∉ Inner n → c.height v = 0 := by
  classical
  have hray (a b : ℤ) (ha : a ≤ 0 ∨ (n : ℤ) ≤ b) : c.height (a, b) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hd := hc c.darts[i] (List.getElem_mem i.isLt)
    generalize hD : c.darts[i] = D at hd ⊢
    rcases D with ⟨⟨x, y⟩, k⟩
    change ClosedWalk.ray (a, b) ⟨(x, y), k⟩ = 0
    by_cases h03 : k = 0 ∨ k = 3
    · rcases h03 with rfl | rfl <;>
      · norm_num [Tri, Inner, u, Prod.add_def] at hd
        simp only [ClosedWalk.ray]
        norm_num
        split_ifs <;> rcases ha with ha | ha <;> grind
    · push Not at h03
      simp [ClosedWalk.ray, h03.1, h03.2]
  have heq (p : Vtx) (k : ZMod 6) (hp : p ∉ Inner n)
      (hq : p + u k ∉ Inner n) : c.height p = c.height (p + u k) := by
    have hm : (⟨p, k⟩ : Dart) ∉ c.darts := by
      grind
    have hn : (⟨p + u k, k + 3⟩ : Dart) ∉ c.darts := by
      intro h
      have hh := (hc _ h).2.2
      rw [add_u_add_u_three] at hh
      exact hh.elim hq hp
    have hh := c.height_sub p k
    rw [List.count_eq_zero.2 hm, List.count_eq_zero.2 hn] at hh
    lia
  have hlower (a : ℕ) : ∀ b : ℤ, b ≤ a → c.height (a, b) = 0 := by
    induction a with
    | zero => intro b _; exact hray 0 b (Or.inl le_rfl)
    | succ a ih =>
      intro b hb
      have he := heq ((a : ℤ), b - 1) 1 (by simp [Inner]; lia)
        (by norm_num [u, Inner, Prod.add_def]; lia)
      have hi := ih (b - 1) (by lia)
      norm_num [u, Prod.add_def] at he
      simpa only [Nat.cast_add, Nat.cast_one] using he.symm.trans hi
  intro v hv
  rcases v with ⟨a, b⟩
  by_cases ha : a ≤ 0
  · exact hray a b (Or.inl ha)
  by_cases hb : (n : ℤ) ≤ b
  · exact hray a b (Or.inr hb)
  have hab : b ≤ a := by simp only [Inner, Set.mem_ofPred_eq] at hv; lia
  have he := hlower a.toNat b (by lia)
  simpa only [Int.toNat_of_nonneg (by lia : 0 ≤ a)] using he

private theorem closedWalk_slack {n : ℕ} (W : WalkData n) (c : ClosedWalk)
    (hc : Closing.NoNegative W c) :
    ∀ p k, Flat n W.f p k → 0 ≤ slack c.height p k := by
  intro p k hf
  refine c.slack_nonneg (p, k) (fun i hi ↦ ?_) fun i hi hj ↦ ?_
  · have hn := hc.1 i hi
    exact ⟨by lia, fun he ↦ hn (by rw [he]; exact hf.swap)⟩
  · have hj' : c.darts[c.next (c.next i)] = c.darts[i].cw.cw := by rw [hj, hi]
    have hn := hc.2 i hi hj'
    exact ⟨by lia, fun he ↦ hn (by rw [he]; exact hf.swap)⟩

public section

/-- A nonzero integral variation flat on the flat rhombi admits a hive-preserving move
with unit edge differences and a strictly smaller remaining edge norm. -/
theorem exists_move {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f) {d : Vtx → ℤ}
    (hd : ∀ v, v ∉ Inner n → d v = 0)
    (hflat : ∀ p k, Flat n f p k → slack d p k = 0) (hne : d ≠ 0) :
    ∃ c : Vtx → ℤ, (∀ v, v ∉ Inner n → c v = 0) ∧
      (∀ p k, |c (p + u k) - c p| ≤ 1) ∧
      (∀ p k, Flat n f p k → 0 ≤ slack c p k) ∧ edgeNorm (d - c) < edgeNorm d := by
  classical
  let W : WalkData n := ⟨f, hf, d, hd, hflat⟩
  obtain ⟨c, hnd, hc, hs, hmaj⟩ := exists_closedWalk W hne (step W) (Good W)
    (exists_good W) (fun _ h => h.step) (Good.finite W) (step_dart W)
    (fun _ h => h.supp_or_mid)
    (fun _ h hm => by simpa using h.mid_step hm)
    (fun _ h ht => h.not_neg_ccw (by simpa using ht))
    (fun _ h h₁ h₂ => h.not_neg_cw_cw h₁ h₂)
    ClosedWalk.height (closedWalk_slack W)
  refine ⟨c.height, height_zero_boundary c hc, c.abs_height_sub_le_one hnd, hs, ?_⟩
  let S := (Set.finite_Icc ((-1 : ℤ), (-1 : ℤ)) ((n : ℤ), (n : ℤ))).toFinset
  apply c.edgeNorm_sub_lt hnd d S ?_ ?_ ?_
  · intro p hp k
    have hnot : p ∉ Set.Icc ((-1 : ℤ), (-1 : ℤ)) ((n : ℤ), (n : ℤ)) := by
      simpa only [S, Set.Finite.mem_toFinset] using hp
    have h0 : d p = 0 := by
      apply hd
      intro hi
      apply hnot
      simp only [Inner, Set.mem_ofPred_eq] at hi
      simp only [Set.mem_Icc, Prod.le_def]
      lia
    have h1 : d (p + u (k : ℕ)) = 0 := by
      apply hd
      intro hi
      apply hnot
      have hb := u_bounds ((k : ℕ) : ZMod 6)
      simp only [Inner, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hi
      simp only [Set.mem_Icc, Prod.le_def]
      lia
    rw [h0, h1]
  · intro D hD
    have hh := hc D hD
    simp only [S, Set.Finite.mem_toFinset, Set.mem_Icc, Prod.le_def]
    simp only [Tri, Set.mem_ofPred_eq] at hh
    constructor <;> constructor <;> constructor <;> lia
  · grind

end
end TriGrid
