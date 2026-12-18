/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# The local hive walk

We implement the frozen WP0 version of Algorithm 3 of Bürgisser and Ikenmeyer,
arXiv:1204.2484v2, §8. Counterclockwise legal turns take precedence.

## Main declarations

* `TriGrid.Good`: the three rows of the WP0 invariant table.
* `TriGrid.step`: the deterministic turn rule, including swerve middles.
* `TriGrid.exists_good`, `TriGrid.Good.step`, `TriGrid.Good.finite`.
* `TriGrid.step_dart`, `TriGrid.Good.supp_or_mid`, `TriGrid.Good.mid_step`.
* `TriGrid.Good.not_neg_ccw`, `TriGrid.Good.not_neg_cw_cw`.
-/

@[expose] public section

namespace TriGrid

/-- The predecessor of a counterclockwise arrival. -/
def Dart.prevCCW (D : Dart) : Dart := ⟨D.p, D.k - 1⟩

/-- The predecessor of a clockwise arrival. -/
def Dart.prevCW (D : Dart) : Dart := ⟨D.p - u (D.k + 2), D.k + 1⟩

/-- Flatness of the rhombus whose diagonal is a dart. -/
def Dart.IsFlat {n : ℕ} (W : WalkData n) (D : Dart) : Prop := Flat n W.f D.p D.k

/-- Flatness of the rhombus in which a turn at this dart is negative. -/
def Dart.NegFlat {n : ℕ} (W : WalkData n) (D : Dart) : Prop :=
  Flat n W.f D.negRhomb.1 D.negRhomb.2

/-- The two-rhombus exclusion in Lemma 8.5. -/
def Dart.FlatPair {n : ℕ} (W : WalkData n) (D : Dart) : Prop :=
  D.NegFlat W ∧ D.cw.NegFlat W

/-- The WP0 table, including containment of the diagonal rhombus. -/
def Good {n : ℕ} (W : WalkData n) (s : State) : Prop :=
  RhombIn n s.D.p s.D.k ∧
    if s.mid then
      s.cw = true ∧ ¬ Supp W.d s.D ∧ Supp W.d s.D.prevCW ∧
        Supp W.d s.D.ccw ∧ s.D.prevCW.NegFlat W ∧ ¬ s.D.NegFlat W
    else
      Supp W.d s.D ∧
        if s.cw then
          Supp W.d s.D.prevCW ∧ ¬ (s.D.IsFlat W ∧ s.D.NegFlat W) ∧
            ¬ s.D.FlatPair W
        else
          ¬ s.D.prevCCW.NegFlat W ∧ ¬ s.D.cw.FlatPair W

/-- A legal counterclockwise turn at a normal state. -/
def LegalCCW {n : ℕ} (W : WalkData n) (s : State) : Prop :=
  Supp W.d s.D.ccw ∧ ¬ s.D.NegFlat W

/-- A legal clockwise turn at a normal state. -/
def LegalCW {n : ℕ} (W : WalkData n) (s : State) : Prop :=
  Supp W.d s.D.cw ∧ ¬ (s.cw = true ∧ s.D.IsFlat W)

/-- Algorithm 3: complete a swerve, prefer a legal ccw turn, then a legal cw turn,
otherwise open a swerve. -/
noncomputable def step {n : ℕ} (W : WalkData n) (s : State) : State := by
  classical
  exact if s.mid then ⟨s.D.ccw, false, false⟩
    else if LegalCCW W s then ⟨s.D.ccw, false, false⟩
    else if LegalCW W s then ⟨s.D.cw, true, false⟩
    else ⟨s.D.cw, true, true⟩

end TriGrid

end

public section

namespace TriGrid

variable {n : ℕ} {W : WalkData n}

private theorem u_eq_cases (k : ZMod 6) :
    u k = if k = 0 then (0, 1) else if k = 1 then (1, 1) else
      if k = 2 then (1, 0) else if k = 3 then (0, -1) else
        if k = 4 then (-1, -1) else (-1, 0) := by
  fin_cases k <;> decide

@[simp] theorem Dart.prevCCW_ccw (D : Dart) : D.ccw.prevCCW = D := by
  simp [Dart.ccw, Dart.prevCCW]

/-- Every step follows the turn recorded in its output state. -/
theorem step_dart (W : WalkData n) (s : State) :
    (TriGrid.step W s).D = if (TriGrid.step W s).cw then s.D.cw else s.D.ccw := by
  classical
  unfold TriGrid.step
  split_ifs <;> simp_all

private theorem step_eq_ccw (W : WalkData n) (s : State) (hm : s.mid = false)
    (hl : LegalCCW W s) : TriGrid.step W s = ⟨s.D.ccw, false, false⟩ := by
  classical
  simp [TriGrid.step, hm, hl]

/-- Unsupported darts occur only at the middle of a clockwise-then-ccw swerve. -/
theorem Good.supp_or_mid {s : State} (h : Good W s) :
    Supp W.d s.D ∨ (s.mid = true ∧ s.cw = true) := by
  rcases s with ⟨D, b, m⟩
  cases m <;> simp_all [Good]

/-- A swerve middle is followed by a supported ccw turn. -/
theorem Good.mid_step {s : State} (h : Good W s) (hm : s.mid = true) :
    ¬ (TriGrid.step W s).cw ∧ Supp W.d (TriGrid.step W s).D ∧ ¬ (TriGrid.step W s).mid := by
  classical
  have hh := h.2
  change (if s.mid then _ else _) at hh
  simp only [hm, ↓reduceIte] at hh
  simpa [TriGrid.step, hm] using hh.2.2.2.1

/-- Counterclockwise steps do not give negative contributions in flat rhombi. -/
theorem Good.not_neg_ccw {s : State} (h : Good W s) (hc : ¬ (TriGrid.step W s).cw) :
    ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2 := by
  classical
  by_cases hm : s.mid = true
  · have hh := h.2
    simp only [hm, ↓reduceIte] at hh
    exact hh.2.2.2.2.2
  · simp only [TriGrid.step, hm, Bool.false_eq_true, ↓reduceIte] at hc
    split at hc
    · rename_i hl
      exact hl.2
    · split at hc <;> contradiction

/-- Boundary vanishing forces each supported crossing to have its whole rhombus inside. -/
theorem WalkData.rhombIn_of_supp (W : WalkData n) {D : Dart} (h : Supp W.d D) :
    RhombIn n D.p D.k := by
  obtain ⟨⟨x, y⟩, k⟩ := D
  have ha := W.hd (x, y)
  have hb := W.hd ((x, y) + u k)
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Supp, RhombIn] at * <;>
    simp_rw [u_eq_cases] at * <;>
    norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def] at * <;>
    grind (splits := 32)

private theorem triangle_finite (n : ℕ) : (Tri n).Finite := by
  apply ((Set.finite_Icc (0 : ℤ) n).prod (Set.finite_Icc (0 : ℤ) n)).subset
  intro p hp
  exact ⟨⟨hp.1, le_trans hp.2.1 hp.2.2⟩,
    ⟨le_trans hp.1 hp.2.1, hp.2.2⟩⟩

/-- The good states form a finite set because their base points lie in a bounded triangle. -/
theorem Good.finite (W : WalkData n) : {s | Good W s}.Finite := by
  have hf := (((triangle_finite n).prod (Set.finite_univ : (Set.univ : Set (ZMod 6)).Finite)).prod
    (Set.finite_univ : (Set.univ : Set (Bool × Bool)).Finite)).image
      (fun q : (Vtx × ZMod 6) × (Bool × Bool) =>
        (⟨⟨q.1.1, q.1.2⟩, q.2.1, q.2.2⟩ : State))
  exact hf.subset fun s hs ↦
    ⟨((s.D.p, s.D.k), (s.cw, s.mid)), ⟨⟨hs.1.1, Set.mem_univ _⟩, Set.mem_univ _⟩, rfl⟩

set_option maxHeartbeats 800000 in
-- Six coordinate cases require separate normalization and linear-arithmetic certificates.

private theorem good_ccw_arrival (W : WalkData n) (D : Dart)
    (hs : Supp W.d D) (hn : ¬ D.prevCCW.NegFlat W) :
    Good W ⟨D, false, false⟩ := by
  have hi0 := W.rhombIn_of_supp (D := D)
  have hf0 := W.hf (D).p (D).k
  have hf1 := W.hf (D.prevCW).p (D.prevCW).k
  have hn4 := W.hf (D.cw).negRhomb.1 (D.cw).negRhomb.2
  have hn6 := W.hf (D.cw.cw).negRhomb.1 (D.cw.cw).negRhomb.2
  obtain ⟨⟨x, y⟩, k⟩ := D
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Good, Dart.FlatPair, Dart.NegFlat, Flat, slack, Dart.negRhomb, Dart.prevCW,
      Dart.prevCCW, Dart.cw, RhombIn, Supp] at * <;>
    simp_rw [u_eq_cases] at * <;>
    norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
    grind (splits := 64)

private theorem good_middle (W : WalkData n) (D : Dart)
    (h : Good W ⟨D, true, true⟩) : Good W ⟨D.ccw, false, false⟩ := by
  have hh := h.2
  simp only [↓reduceIte] at hh
  apply good_ccw_arrival W D.ccw hh.2.2.2.1
  simpa only [Dart.prevCCW_ccw] using hh.2.2.2.2.2

private theorem good_ccw (W : WalkData n) (D : Dart) (b : Bool)
    (hl : LegalCCW W ⟨D, b, false⟩) : Good W ⟨D.ccw, false, false⟩ := by
  apply good_ccw_arrival W D.ccw hl.1
  simpa only [Dart.prevCCW_ccw] using hl.2

set_option maxHeartbeats 3200000 in
-- We normalize both incoming turns in six directions before solving the local inequalities.
private theorem good_cw (W : WalkData n) (D : Dart) (b : Bool)
    (h : Good W ⟨D, b, false⟩) (hl : LegalCW W ⟨D, b, false⟩) :
    Good W ⟨D.cw, true, false⟩ := by
  have hi4 := W.rhombIn_of_supp (D := D.cw)
  have hf1 := W.hf (D.prevCW).p (D.prevCW).k
  have hn4 := W.hf (D.cw).negRhomb.1 (D.cw).negRhomb.2
  have hn7 := W.hf (D.cw.cw.cw).negRhomb.1 (D.cw.cw.cw).negRhomb.2
  have hf0 := W.hf (D).p (D).k
  have hi1 := W.rhombIn_of_supp (D := D.prevCW)
  obtain ⟨⟨x, y⟩, k⟩ := D
  cases b <;>
    rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Good, LegalCW, Dart.FlatPair, Dart.IsFlat, Dart.NegFlat, Flat, slack,
        Dart.negRhomb, Dart.prevCW, Dart.prevCCW, Dart.cw, RhombIn, Supp] at * <;>
      simp_rw [u_eq_cases] at * <;>
      norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
      grind (splits := 64)

set_option maxHeartbeats 3200000 in
-- The two incoming turns and six directions include all containment and swerve conditions.
private theorem good_swerve (W : WalkData n) (D : Dart) (b : Bool)
    (h : Good W ⟨D, b, false⟩) (hl : ¬ LegalCCW W ⟨D, b, false⟩)
    (hr : ¬ LegalCW W ⟨D, b, false⟩) : Good W ⟨D.cw, true, true⟩ := by
  have hf1 := W.hf (D.prevCW).p (D.prevCW).k
  have hn4 := W.hf (D.cw).negRhomb.1 (D.cw).negRhomb.2
  have hn7 := W.hf (D.cw.cw.cw).negRhomb.1 (D.cw.cw.cw).negRhomb.2
  have hz0 := W.hflat (D).negRhomb.1 (D).negRhomb.2
  have hd4 := W.hflat (D.cw).p (D.cw).k
  have hd0 := W.hflat (D).p (D).k
  have hi1 := W.rhombIn_of_supp (D := D.prevCW)
  have hz1 := W.hflat (D.prevCW).negRhomb.1 (D.prevCW).negRhomb.2
  obtain ⟨⟨x, y⟩, k⟩ := D
  cases b <;>
    rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Good, LegalCCW, LegalCW, Dart.FlatPair, Dart.IsFlat, Dart.NegFlat, Flat,
        slack, Dart.negRhomb, Dart.prevCW, Dart.prevCCW, Dart.cw, Dart.ccw, RhombIn,
        Supp] at * <;>
      simp_rw [u_eq_cases] at * <;>
      norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
      grind (splits := 64)

/-- The frozen local invariant is preserved by Algorithm 3. -/
theorem Good.step {s : State} (h : Good W s) : Good W (TriGrid.step W s) := by
  classical
  rcases s with ⟨D, b, m⟩
  cases m
  · by_cases hl : LegalCCW W ⟨D, b, false⟩
    · simpa [TriGrid.step, hl] using good_ccw W D b hl
    · by_cases hr : LegalCW W ⟨D, b, false⟩
      · simpa [TriGrid.step, hl, hr] using good_cw W D b h hr
      · simpa [TriGrid.step, hl, hr] using good_swerve W D b h hl hr
  · have hb : b = true := by simpa [Good] using h.2.1
    subst b
    simpa [TriGrid.step] using good_middle W D h

/-- A nonzero boundary-vanishing variation has a supported crossing. -/
private theorem exists_supp (W : WalkData n) (hne : W.d ≠ 0) :
    ∃ D : Dart, Supp W.d D := by
  classical
  let S : Set Vtx := {p | W.d p ≠ 0}
  have hs : S.Finite := (triangle_finite n).subset fun p hp => by
    have hi : p ∈ Inner n := by
      by_contra hi
      exact hp (W.hd p hi)
    exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
  have hneS : S.Nonempty := by
    by_contra h
    apply hne
    funext p
    by_contra hp
    exact h ⟨p, hp⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image S Prod.snd hs hneS
  have hz : W.d (p + u 0) = 0 := by
    by_contra h
    have hh := hmax (p + u 0) h
    simp [u, Prod.add_def] at hh
  by_cases hpos : 0 < W.d p
  · exact ⟨⟨p, 0⟩, by simpa [Supp, hz] using hpos⟩
  · refine ⟨⟨p + u 0, 3⟩, ?_⟩
    have he : p + u 0 + u 3 = p := by
      ext <;> simp [u, Prod.add_def]
    simp only [Supp, he, hz]
    have hnp : W.d p ≠ 0 := hp
    lia

/-- Flatness of the blocking rhombus transports a supported crossing in a fixed direction. -/
private theorem supp_transport (W : WalkData n) (D : Dart) (hs : Supp W.d D)
    (hf : D.prevCCW.NegFlat W) : Supp W.d ⟨D.p + u (D.k - 1), D.k⟩ := by
  have hh := W.hflat _ _ hf
  obtain ⟨⟨x, y⟩, k⟩ := D
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Supp, Dart.prevCCW, Dart.negRhomb, slack] at * <;>
    simp_rw [u_eq_cases] at * <;>
    norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
    grind (splits := 64)

/-- Every nonzero variation admits a good state. Flat blocking rhombi transport support;
we choose an extremal supported crossing, where this transport cannot continue. -/
theorem exists_good (W : WalkData n) (hne : W.d ≠ 0) : ∃ s, Good W s := by
  classical
  obtain ⟨D, hD⟩ := exists_supp W hne
  let S : Set Vtx := {p | Supp W.d ⟨p, D.k⟩}
  have hs : S.Finite := (triangle_finite n).subset fun p hp =>
    (W.rhombIn_of_supp hp).1
  let score : Vtx → ℤ := fun p =>
    if D.k = 0 then -p.1 else if D.k = 1 then p.2 else if D.k = 2 then p.1 + p.2 else
      if D.k = 3 then p.1 else if D.k = 4 then -p.2 else -p.1 - p.2
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image S score hs ⟨D.p, hD⟩
  refine ⟨⟨⟨p, D.k⟩, false, false⟩, good_ccw_arrival W _ hp ?_⟩
  intro hf
  have ht := supp_transport W ⟨p, D.k⟩ hp hf
  have hm := hmax (p + u (D.k - 1)) ht
  obtain ⟨q, k⟩ := D
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_rw [u_eq_cases] at hm <;>
    norm_num (config := {decide := true}) [score, Prod.add_def] at hm <;> lia

private theorem cw_flat_iff (W : WalkData n) (D : Dart) :
    D.cw.IsFlat W ↔ D.NegFlat W := by
  obtain ⟨⟨x, y⟩, k⟩ := D
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Dart.IsFlat, Dart.NegFlat, Flat, RhombIn, slack, Dart.cw,
      Dart.negRhomb] at * <;>
    simp_rw [u_eq_cases] at * <;>
    norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
    grind (splits := 64)

private theorem cw_flat_forces_ccw (W : WalkData n) (D : Dart)
    (h : Good W ⟨D, true, false⟩) (hf : D.IsFlat W) :
    LegalCCW W ⟨D, true, false⟩ := by
  have hz := W.hflat _ _ hf
  obtain ⟨⟨x, y⟩, k⟩ := D
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Good, LegalCCW, Dart.FlatPair, Dart.IsFlat, Dart.NegFlat, Dart.prevCW,
      Dart.negRhomb, Dart.ccw, Dart.cw, Flat, slack, Supp] at * <;>
    simp_rw [u_eq_cases] at * <;>
    norm_num (config := {decide := true}) [Tri, Inner, Prod.add_def, Prod.sub_def] at * <;>
    grind (splits := 64)

/-- Two clockwise steps do not give a negative contribution in a flat rhombus. -/
theorem Good.not_neg_cw_cw {s : State} (h : Good W s)
    (h₁ : (TriGrid.step W s).cw = true) (h₂ : (TriGrid.step W (TriGrid.step W s)).cw = true) :
    ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2 := by
  classical
  intro hf
  have hs := h.step
  have he : (TriGrid.step W s).D = s.D.cw := by simpa [h₁] using step_dart W s
  have hflat : (TriGrid.step W s).D.IsFlat W := by
    rw [he, cw_flat_iff]
    exact hf
  by_cases hm : (TriGrid.step W s).mid = true
  · have hh := hs.mid_step hm
    simp [h₂] at hh
  · have hm' : (TriGrid.step W s).mid = false := Bool.eq_false_iff.mpr hm
    have hstate : TriGrid.step W s = ⟨(TriGrid.step W s).D, true, false⟩ := by
      cases hv : TriGrid.step W s with
      | mk D b m => simp_all
    have hs' : Good W ⟨(TriGrid.step W s).D, true, false⟩ := hstate ▸ hs
    have hl : LegalCCW W (TriGrid.step W s) := cw_flat_forces_ccw W _ hs' hflat
    rw [step_eq_ccw W (TriGrid.step W s) hm' hl] at h₂
    cases h₂

end TriGrid
