/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-!
# Crossing numbers and heights of closed triangular-grid walks

We define the height of a closed walk by signed crossings of an upward lattice ray.
A discrete divergence identity on triangular faces gives its differences on every edge.
Distinct darts give unit edge differences, exclusion of negative rhombus passes gives
nonnegative slack, and a strict support majority gives strict decrease of the edge norm.

The finite-support condition in the norm theorem is explicit: the frozen `edgeNorm` is
zero when its summand has infinite support. A rhombus pass is excluded in both orientations
of its short diagonal.

## Main declarations

* `TriGrid.ClosedWalk.height`, `TriGrid.ClosedWalk.height_sub`.
* `TriGrid.ClosedWalk.abs_height_sub_le_one`.
* `TriGrid.ClosedWalk.slack_nonneg`.
* `TriGrid.ClosedWalk.edgeNorm_sub_lt`.
-/

@[expose] public section

namespace TriGrid
namespace ClosedWalk

/-- The support comparison is decidable over integer heights. -/
instance instDecidableSupp (d : Vtx → ℤ) (D : Dart) : Decidable (Supp d D) :=
  inferInstanceAs (Decidable (d (D.p + u D.k) < d D.p))

/-- Signed contribution of a dart to the upward lattice ray from a vertex. -/
def ray (p : Vtx) (D : Dart) : ℤ :=
  (if D.k = 0 ∧ D.p.1 = p.1 ∧ p.2 ≤ D.p.2 then 1 else 0) -
    (if D.k = 3 ∧ D.p.1 = p.1 ∧ p.2 < D.p.2 then 1 else 0)

/-- Crossing number of an oriented primal edge. -/
def crossing (p : Vtx) (k : ZMod 6) (D : Dart) : ℤ :=
  (if D = ⟨p, k⟩ then 1 else 0) - (if D = ⟨p + u k, k + 3⟩ then 1 else 0)

/-- Base of the triangular face from which a dart departs. -/
def sourceBase (D : Dart) : Vtx :=
  D.p + ![(-1, 0), (0, 0), (0, 0), (0, -1), (-1, -1), (-1, -1)] D.k

/-- Indicator of the vertical half-strip of triangular faces based above `p`. -/
def strip (p : Vtx) (D : Dart) : ℤ :=
  if (sourceBase D).1 = p.1 ∧ p.2 ≤ (sourceBase D).2 then 1 else 0

/-- Indicator of the downward triangular face based at `p`. -/
def face (p : Vtx) (D : Dart) : ℤ :=
  if (D.k = 0 ∨ D.k = 2 ∨ D.k = 4) ∧ sourceBase D = p then 1 else 0

/-- The winding height, normalized to vanish above the walk. -/
def height (c : ClosedWalk) (p : Vtx) : ℤ :=
  ∑ i : Fin c.darts.length, ray p c.darts[i]

end ClosedWalk
end TriGrid

namespace TriGrid.ClosedWalk
private theorem direction_add_one : ∀ k : ZMod 6,
    k + 1 = ![(1 : ZMod 6), 2, 3, 4, 5, 0] k := fun k ↦ by fin_cases k <;> rfl

private theorem direction_add_two : ∀ k : ZMod 6,
    k + 2 = ![(2 : ZMod 6), 3, 4, 5, 0, 1] k := fun k ↦ by fin_cases k <;> rfl

private theorem direction_add_three : ∀ k : ZMod 6,
    k + 3 = ![(3 : ZMod 6), 4, 5, 0, 1, 2] k := fun k ↦ by fin_cases k <;> rfl

private theorem direction_add_four : ∀ k : ZMod 6,
    k + 4 = ![(4 : ZMod 6), 5, 0, 1, 2, 3] k := fun k ↦ by fin_cases k <;> rfl

private theorem direction_add_five : ∀ k : ZMod 6,
    k + 5 = ![(5 : ZMod 6), 0, 1, 2, 3, 4] k := fun k ↦ by fin_cases k <;> rfl

private theorem direction_sub_one : ∀ k : ZMod 6,
    k - 1 = ![(5 : ZMod 6), 0, 1, 2, 3, 4] k := fun k ↦ by fin_cases k <;> rfl

attribute [local simp] direction_add_one direction_add_two direction_add_three
  direction_add_four direction_add_five direction_sub_one

private theorem sourceBase_turn (D : Dart) : sourceBase D.ccw = sourceBase D.cw := by
  rcases D with ⟨⟨a, b⟩, k⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [sourceBase, Dart.ccw, Dart.cw, u, Prod.add_def]

private theorem ray_sub_zero (p : Vtx) (D : Dart) :
    ray p D - ray (p + u 0) D = crossing p 0 D := by
  rcases p with ⟨a, b⟩
  rcases D with ⟨⟨x, y⟩, k⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [ray, crossing, u, Dart.mk.injEq, Prod.mk.injEq]
    simp (config := { decide := true })
  all_goals
    split_ifs <;> grind

private theorem ray_sub_two (p : Vtx) (D : Dart) :
    ray p D - ray (p + u 2) D - crossing p 2 D = strip p D.ccw - strip p D := by
  rcases p with ⟨a, b⟩
  rcases D with ⟨⟨x, y⟩, k⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [ray, crossing, strip, sourceBase, Dart.ccw, u, Dart.mk.injEq, Prod.mk.injEq]
    simp (config := { decide := true })
  all_goals
    split_ifs <;> grind

private theorem crossing_triangle (p : Vtx) (D : Dart) :
    crossing p 2 D + crossing (p + u 2) 0 D - crossing p 1 D =
      face p D - face p D.ccw := by
  rcases p with ⟨a, b⟩
  rcases D with ⟨⟨x, y⟩, k⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [crossing, face, sourceBase, Dart.ccw, u, Dart.mk.injEq, Prod.mk.injEq]
    simp (config := { decide := true })
  all_goals
    split_ifs <;> grind

private theorem face_turn (p : Vtx) (D : Dart) : face p D.ccw = face p D.cw := by
  have h : ∀ j : ZMod 6, (j + 1 = 0 ∨ j + 1 = 2 ∨ j + 1 = 4) ↔
      (j - 1 = 0 ∨ j - 1 = 2 ∨ j - 1 = 4) := by decide
  have hk : (D.ccw.k = 0 ∨ D.ccw.k = 2 ∨ D.ccw.k = 4) ↔
      (D.cw.k = 0 ∨ D.cw.k = 2 ∨ D.cw.k = 4) := h D.k
  simp only [face, sourceBase_turn, hk]

/-- The successor permutation of the cyclic dart indices. -/
def next (c : ClosedWalk) : Equiv.Perm (Fin c.darts.length) := finRotate _

/-- The frozen cyclic chain condition expressed using its successor permutation. -/
theorem chain_next (c : ClosedWalk) (i : Fin c.darts.length) :
    c.darts[c.next i] = c.darts[i].ccw ∨ c.darts[c.next i] = c.darts[i].cw := by
  let : NeZero c.darts.length := ⟨List.length_pos_of_ne_nil c.ne_nil |>.ne'⟩
  simpa [next, finRotate_apply, Fin.add_def] using c.chain i

private theorem sum_next (c : ClosedWalk) (f : Fin c.darts.length → ℤ) :
    ∑ i, f (c.next i) = ∑ i, f i := Equiv.sum_comp c.next f

private theorem sum_match (l : List Dart) (f : Dart → ℤ) (D : Dart) :
    ∑ i : Fin l.length, (if l[i] = D then f l[i] else 0) = f D * l.count D := by
  induction l with
  | nil => simp
  | cons E l ih =>
    simp only [Fin.getElem_fin] at ih
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]
    by_cases h : E = D
    · simp [h, mul_add, add_comm]
    · simp [h]

private theorem sum_crossing (l : List Dart) (p : Vtx) (k : ZMod 6) :
    ∑ i : Fin l.length, crossing p k l[i] =
      (l.count ⟨p, k⟩ : ℤ) - l.count ⟨p + u k, k + 3⟩ := by
  simp only [crossing, Finset.sum_sub_distrib]
  rw [sum_match l (fun _ => 1) ⟨p, k⟩,
    sum_match l (fun _ => 1) ⟨p + u k, k + 3⟩, one_mul, one_mul]

private theorem height_sub_zero (c : ClosedWalk) (p : Vtx) :
    height c p - height c (p + u 0) = ∑ i : Fin c.darts.length, crossing p 0 c.darts[i] := by
  simp only [height, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => ray_sub_zero p c.darts[i])

private theorem height_sub_two (c : ClosedWalk) (p : Vtx) :
    height c p - height c (p + u 2) = ∑ i : Fin c.darts.length, crossing p 2 c.darts[i] := by
  have h : height c p - height c (p + u 2) -
      ∑ i : Fin c.darts.length, crossing p 2 c.darts[i] = 0 := by
    calc
      _ = ∑ i : Fin c.darts.length,
          (ray p c.darts[i] - ray (p + u 2) c.darts[i] - crossing p 2 c.darts[i]) := by
        simp [height, Finset.sum_sub_distrib]
      _ = ∑ i : Fin c.darts.length, (strip p c.darts[c.next i] - strip p c.darts[i]) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ray_sub_two]
        rcases c.chain_next i with h | h
        · rw [h]
        · simp only [h, strip, sourceBase_turn]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_next c (fun i => strip p c.darts[i])]
        exact sub_self _
  lia

private theorem height_sub_one (c : ClosedWalk) (p : Vtx) :
    height c p - height c (p + u 1) = ∑ i : Fin c.darts.length, crossing p 1 c.darts[i] := by
  have ht : (∑ i : Fin c.darts.length, crossing p 2 c.darts[i]) +
      (∑ i : Fin c.darts.length, crossing (p + u 2) 0 c.darts[i]) -
      (∑ i : Fin c.darts.length, crossing p 1 c.darts[i]) = 0 := by
    calc
      _ = ∑ i : Fin c.darts.length, (face p c.darts[i] - face p c.darts[c.next i]) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [crossing_triangle]
        rcases c.chain_next i with h | h
        · rw [h]
        · rw [h, face_turn]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_next c (fun i => face p c.darts[i])]
        exact sub_self _
  have hz := c.height_sub_zero (p + u 2)
  have hh := c.height_sub_two p
  have hu : p + u 2 + u 0 = p + u 1 := by
    simp [u, Prod.add_def]
  rw [hu] at hz
  lia

/-- Edge differences of the winding height are signed dart crossing counts. -/
theorem height_sub (c : ClosedWalk) (p : Vtx) (k : ZMod 6) :
    c.height p - c.height (p + u k) =
      (c.darts.count ⟨p, k⟩ : ℤ) - c.darts.count ⟨p + u k, k + 3⟩ := by
  have h0 (q : Vtx) := (c.height_sub_zero q).trans (sum_crossing c.darts q 0)
  have h1 (q : Vtx) := (c.height_sub_one q).trans (sum_crossing c.darts q 1)
  have h2 (q : Vtx) := (c.height_sub_two q).trans (sum_crossing c.darts q 2)
  rcases p with ⟨a, b⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 _
  · exact h1 _
  · exact h2 _
  · have hh := congrArg Neg.neg (h0 ((a, b) + u 3))
    simpa [show (3 : ZMod 6) + 3 = 0 from rfl, u, Prod.add_def, neg_sub] using hh
  · have hh := congrArg Neg.neg (h1 ((a, b) + u 4))
    simpa [show (1 : ZMod 6) + 3 = 4 from rfl,
      show (4 : ZMod 6) + 3 = 1 from rfl, u, Prod.add_def, neg_sub] using hh
  · have hh := congrArg Neg.neg (h2 ((a, b) + u 5))
    simpa [show (2 : ZMod 6) + 3 = 5 from rfl,
      show (5 : ZMod 6) + 3 = 2 from rfl, u, Prod.add_def, neg_sub] using hh

/-- Distinct darts give edge differences of absolute value at most one. -/
theorem abs_height_sub_le_one (c : ClosedWalk) (hnd : c.darts.Nodup)
    (p : Vtx) (k : ZMod 6) : |c.height (p + u k) - c.height p| ≤ 1 := by
  have ha := List.nodup_iff_count_le_one.1 hnd (Dart.mk p k)
  have hb := List.nodup_iff_count_le_one.1 hnd (Dart.mk (p + u k) (k + 3))
  have hh := c.height_sub p k
  rw [abs_le]
  constructor <;> lia

/-- The same short diagonal with its opposite orientation. -/
def swapRhomb (ρ : Vtx × ZMod 6) : Vtx × ZMod 6 := (ρ.1 + u ρ.2, ρ.2 + 3)

/-- A dart entering the rhombus on one of its two negatively weighted sides. -/
def negativeEntry (ρ : Vtx × ZMod 6) (D : Dart) : Prop :=
  D = ⟨ρ.1 + u (ρ.2 + 1), ρ.2 + 4⟩ ∨ D = ⟨ρ.1 + u (ρ.2 - 1), ρ.2 + 1⟩

/-- A dart leaving the rhombus on one of its two positively weighted sides. -/
def positiveExit (ρ : Vtx × ZMod 6) (D : Dart) : Prop :=
  D = ⟨ρ.1, ρ.2 + 1⟩ ∨ D = ⟨ρ.1 + u ρ.2, ρ.2 + 4⟩

/-- The two entry sides of a rhombus can be recognized by equality of darts. -/
instance instDecidableNegativeEntry (ρ : Vtx × ZMod 6) (D : Dart) :
    Decidable (negativeEntry ρ D) :=
  inferInstanceAs (Decidable
    (D = ⟨ρ.1 + u (ρ.2 + 1), ρ.2 + 4⟩ ∨ D = ⟨ρ.1 + u (ρ.2 - 1), ρ.2 + 1⟩))

/-- The two exit sides of a rhombus can be recognized by equality of darts. -/
instance instDecidablePositiveExit (ρ : Vtx × ZMod 6) (D : Dart) :
    Decidable (positiveExit ρ D) :=
  inferInstanceAs (Decidable (D = ⟨ρ.1, ρ.2 + 1⟩ ∨ D = ⟨ρ.1 + u ρ.2, ρ.2 + 4⟩))

private theorem negativeEntry_negRhomb (ρ : Vtx × ZMod 6) (D : Dart)
    (h : negativeEntry ρ D) : D.negRhomb = ρ ∨ D.negRhomb = swapRhomb ρ := by
  rcases ρ with ⟨p, k⟩
  rcases h with rfl | rfl
  · left
    have hu : u (k + 1) + u (k + 4) = 0 := by fin_cases k <;> decide
    have hk : k + 4 + 2 = k := by
      rw [add_assoc, show (4 : ZMod 6) + 2 = 0 from rfl, add_zero]
    change (p + u (k + 1) + u (k + 4), k + 4 + 2) = (p, k)
    rw [add_assoc, hu, add_zero, hk]
  · right
    have hu : u (k - 1) + u (k + 1) = u k := by fin_cases k <;> decide
    have hk : k + 1 + 2 = k + 3 := by abel
    change (p + u (k - 1) + u (k + 1), k + 1 + 2) = (p + u k, k + 3)
    rw [add_assoc, hu, hk]

private theorem negativeEntry_exit (ρ : Vtx × ZMod 6) (D : Dart)
    (h : negativeEntry ρ D) : positiveExit ρ D.cw.ccw := by
  rcases ρ with ⟨p, k⟩
  rcases h with rfl | rfl
  · right
    have hu : u (k + 1) + u (k + 4 + 1) = u k := by fin_cases k <;> decide
    have hk : k + 4 - 1 + 1 = k + 4 := by abel
    change (⟨p + u (k + 1) + u (k + 4 + 1), k + 4 - 1 + 1⟩ : Dart) =
      ⟨p + u k, k + 4⟩
    rw [add_assoc, hu, hk]
  · left
    have hu : u (k - 1) + u (k + 1 + 1) = 0 := by fin_cases k <;> decide
    have hk : k + 1 - 1 + 1 = k + 1 := by abel
    change (⟨p + u (k - 1) + u (k + 1 + 1), k + 1 - 1 + 1⟩ : Dart) = ⟨p, k + 1⟩
    rw [add_assoc, hu, add_zero, hk]

private theorem slack_crossing (c : ClosedWalk) (p : Vtx) (k : ZMod 6) :
    slack c.height p k =
      ∑ i : Fin c.darts.length,
        (crossing p (k + 1) c.darts[i] -
          crossing (p + u (k - 1)) (k + 1) c.darts[i]) := by
  have hu : p + u (k - 1) + u (k + 1) = p + u k := by
    have hh : u (k - 1) + u (k + 1) = u k := by fin_cases k <;> decide
    rw [add_assoc, hh]
  have h1 := (c.height_sub p (k + 1)).trans (sum_crossing c.darts p (k + 1)).symm
  have h2 := (c.height_sub (p + u (k - 1)) (k + 1)).trans
    (sum_crossing c.darts (p + u (k - 1)) (k + 1)).symm
  rw [hu] at h2
  rw [Finset.sum_sub_distrib]
  unfold slack
  lia

private theorem crossing_slack_indicator (ρ : Vtx × ZMod 6) (D : Dart) :
    crossing ρ.1 (ρ.2 + 1) D - crossing (ρ.1 + u (ρ.2 - 1)) (ρ.2 + 1) D =
      (if positiveExit ρ D then (1 : ℤ) else 0) -
        (if negativeEntry ρ D then (1 : ℤ) else 0) := by
  rcases ρ with ⟨⟨a, b⟩, k⟩
  rcases D with ⟨⟨x, y⟩, j⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases direction_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [crossing, positiveExit, negativeEntry, u, Dart.mk.injEq, Prod.mk.injEq]
    simp (config := { decide := true })
  all_goals
    split_ifs <;> grind

/-- No negative acute-corner turn or obtuse-corner pair gives nonnegative slack.
Both orientations of the short diagonal are included in the hypotheses. -/
theorem slack_nonneg (c : ClosedWalk) (ρ : Vtx × ZMod 6)
    (hccw : ∀ i : Fin c.darts.length, c.darts[c.next i] = c.darts[i].ccw →
      c.darts[i].negRhomb ≠ ρ ∧ c.darts[i].negRhomb ≠ swapRhomb ρ)
    (hcwcw : ∀ i : Fin c.darts.length, c.darts[c.next i] = c.darts[i].cw →
      c.darts[c.next (c.next i)] = c.darts[c.next i].cw →
      c.darts[i].negRhomb ≠ ρ ∧ c.darts[i].negRhomb ≠ swapRhomb ρ) :
    0 ≤ slack c.height ρ.1 ρ.2 := by
  classical
  have hpass (i : Fin c.darts.length) (hi : negativeEntry ρ c.darts[i]) :
      positiveExit ρ c.darts[c.next (c.next i)] := by
    have hn := negativeEntry_negRhomb ρ c.darts[i] hi
    have hfirst : c.darts[c.next i] = c.darts[i].cw := by
      rcases c.chain_next i with hh | hh
      · exact False.elim (hn.elim (hccw i hh).1 (hccw i hh).2)
      · exact hh
    have hsecond : c.darts[c.next (c.next i)] = c.darts[c.next i].ccw := by
      rcases c.chain_next (c.next i) with hh | hh
      · exact hh
      · exact False.elim (hn.elim (hcwcw i hfirst hh).1 (hcwcw i hfirst hh).2)
    rw [hsecond, hfirst]
    exact negativeEntry_exit ρ c.darts[i] hi
  have hcount : (∑ i : Fin c.darts.length,
      if negativeEntry ρ c.darts[i] then (1 : ℤ) else 0) ≤
      ∑ i : Fin c.darts.length, if positiveExit ρ c.darts[i] then (1 : ℤ) else 0 := by
    calc
      _ ≤ ∑ i : Fin c.darts.length,
          if positiveExit ρ c.darts[c.next (c.next i)] then (1 : ℤ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : negativeEntry ρ c.darts[i]
        · simp_all
        · lia
      _ = _ :=
        (sum_next c (fun i =>
          if positiveExit ρ c.darts[c.next i] then (1 : ℤ) else 0)).trans
          (sum_next c (fun i => if positiveExit ρ c.darts[i] then (1 : ℤ) else 0))
  rw [slack_crossing]
  simp_rw [crossing_slack_indicator (ρ := ρ)]
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.2 hcount

/-- The contribution of a dart to the support majority. -/
def vote (d : Vtx → ℤ) (D : Dart) : ℤ :=
  if d (D.p + u D.k) < d D.p then 1 else -1

/-- The vote assigned to the unique unoriented edge represented by a dart. -/
noncomputable def edgeWeight (d : Vtx → ℤ) (p : Vtx) (k : Fin 3) (D : Dart) : ℤ :=
  (if D = ⟨p, (k : ℕ)⟩ then vote d D else 0) +
    (if D = ⟨p + u (k : ℕ), (k : ℕ) + 3⟩ then vote d D else 0)

/-- The base of the representative of an unoriented edge in directions `0, 1, 2`. -/
def edgeBase (D : Dart) : Vtx := if D.k.val < 3 then D.p else D.p + u D.k

private theorem sum_edgeWeight (l : List Dart) (d : Vtx → ℤ) (p : Vtx) (k : Fin 3) :
    ∑ i : Fin l.length, edgeWeight d p k l[i] =
      vote d ⟨p, (k : ℕ)⟩ * l.count ⟨p, (k : ℕ)⟩ +
        vote d ⟨p + u (k : ℕ), (k : ℕ) + 3⟩ *
          l.count ⟨p + u (k : ℕ), (k : ℕ) + 3⟩ := by
  simp only [edgeWeight, Finset.sum_add_distrib, sum_match]

private theorem sum_directions_edgeWeight (d : Vtx → ℤ) (p : Vtx) (D : Dart) :
    ∑ k : Fin 3, edgeWeight d p k D = if p = edgeBase D then vote d D else 0 := by
  unfold edgeWeight
  generalize vote d D = z
  rcases p with ⟨a, b⟩
  rcases D with ⟨⟨x, y⟩, k⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, edgeBase, u, Dart.mk.injEq,
      Prod.mk.injEq]
    simp (config := { decide := true })
    split_ifs <;> grind

private theorem sum_vertices_edgeWeight (d : Vtx → ℤ) (S : Finset Vtx) (D : Dart)
    (hD : D.p ∈ S ∧ D.p + u D.k ∈ S) :
    ∑ p ∈ S, ∑ k : Fin 3, edgeWeight d p k D = vote d D := by
  have hb : edgeBase D ∈ S := by unfold edgeBase; split <;> simp_all
  simp_rw [sum_directions_edgeWeight]
  simp [hb]

private theorem sum_vote (l : List Dart) (d : Vtx → ℤ) :
    ∑ i : Fin l.length, vote d l[i] =
      ((l.filter fun D => Supp d D).length : ℤ) -
        (l.filter fun D => ¬ Supp d D).length := by
  induction l with
  | nil => simp
  | cons D l ih =>
    simp only [Fin.getElem_fin] at ih
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]
    rw [show vote d D = (if Supp d D then (1 : ℤ) else -1) from rfl]
    by_cases h : Supp d D <;> simp [h] <;> lia

private theorem abs_improvement (a m n : ℤ)
    (hm : 0 ≤ m ∧ m ≤ 1) (hn : 0 ≤ n ∧ n ≤ 1) :
    m * (if 0 < a then 1 else -1) + n * (if a < 0 then 1 else -1) ≤
      |a| - |a - (m - n)| := by
  grind

private theorem add_u_add_u_three (p : Vtx) (k : Fin 3) :
    p + u (k : ℕ) + u ((k : ℕ) + 3) = p := by
  have hh : u ((k : ℕ) + 3) = -u (k : ℕ) := by fin_cases k <;> decide
  rw [hh]; abel

private theorem edge_improvement (c : ClosedWalk) (hnd : c.darts.Nodup)
    (d : Vtx → ℤ) (p : Vtx) (k : Fin 3) :
    (∑ i : Fin c.darts.length, edgeWeight d p k c.darts[i]) ≤
      |d (p + u (k : ℕ)) - d p| -
        |(d - c.height) (p + u (k : ℕ)) - (d - c.height) p| := by
  have hm := List.nodup_iff_count_le_one.1 hnd (Dart.mk p (k : ℕ))
  have hn := List.nodup_iff_count_le_one.1 hnd (Dart.mk (p + u (k : ℕ)) ((k : ℕ) + 3))
  have hu := add_u_add_u_three p k
  rw [sum_edgeWeight]
  have hh := c.height_sub p (k : ℕ)
  have ha := abs_improvement (d p - d (p + u (k : ℕ)))
    (c.darts.count ⟨p, (k : ℕ)⟩) (c.darts.count ⟨p + u (k : ℕ), (k : ℕ) + 3⟩)
    (by constructor <;> lia) (by constructor <;> lia)
  simp only [vote, hu] at ha ⊢
  have hpos : (d (p + u (k : ℕ)) < d p) = (0 < d p - d (p + u (k : ℕ))) := propext (by lia)
  have hneg : (d p < d (p + u (k : ℕ))) = (d p - d (p + u (k : ℕ)) < 0) := propext (by lia)
  simp only [hpos, hneg]
  have hval : (d - c.height) p - (d - c.height) (p + u (k : ℕ)) =
      d p - d (p + u (k : ℕ)) -
        ((c.darts.count ⟨p, (k : ℕ)⟩ : ℤ) -
          c.darts.count ⟨p + u (k : ℕ), (k : ℕ) + 3⟩) := by
    simp only [Pi.sub_apply]
    lia
  rw [abs_sub_comm (d (p + u (k : ℕ))) (d p),
    abs_sub_comm ((d - c.height) (p + u (k : ℕ))) ((d - c.height) p), hval]
  simpa [mul_comm] using ha

private theorem edgeNorm_eq_sum (d : Vtx → ℤ) (S : Finset Vtx)
    (hS : ∀ p, p ∉ S → ∀ k : Fin 3, d (p + u (k : ℕ)) = d p) :
    edgeNorm d = ∑ p ∈ S, ∑ k : Fin 3, |d (p + u (k : ℕ)) - d p| := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra hn
  have hz : (∑ k : Fin 3, |d (p + u (k : ℕ)) - d p|) = 0 := by simp [hS p hn]
  exact hp hz

private theorem height_edges_vanish (c : ClosedWalk) (S : Finset Vtx)
    (hS : ∀ D ∈ c.darts, D.p ∈ S ∧ D.p + u D.k ∈ S)
    (p : Vtx) (hp : p ∉ S) (k : Fin 3) : c.height (p + u (k : ℕ)) = c.height p := by
  have hm : (⟨p, (k : ℕ)⟩ : Dart) ∉ c.darts := by
    grind
  have hn : (⟨p + u (k : ℕ), (k : ℕ) + 3⟩ : Dart) ∉ c.darts := by
    intro h
    have hh := (hS _ h).2
    exact hp (add_u_add_u_three p k ▸ hh)
  have hh := c.height_sub p (k : ℕ)
  rw [List.count_eq_zero.2 hm, List.count_eq_zero.2 hn] at hh
  lia

/-- B–I `cla:connectedness:morethanhalf`, with finite edge support made explicit.
`S` contains both endpoints of every dart, and all nonzero edge differences of `d`.
The latter condition is essential for the frozen finite-support norm. -/
theorem edgeNorm_sub_lt (c : ClosedWalk) (hnd : c.darts.Nodup) (d : Vtx → ℤ)
    (S : Finset Vtx)
    (hS : ∀ p, p ∉ S → ∀ k : Fin 3, d (p + u (k : ℕ)) = d p)
    (hcS : ∀ D ∈ c.darts, D.p ∈ S ∧ D.p + u D.k ∈ S)
    (hmaj : (c.darts.filter fun D => ¬ Supp d D).length <
      (c.darts.filter fun D => Supp d D).length) :
    edgeNorm (d - c.height) < edgeNorm d := by
  have hsub : ∀ p, p ∉ S → ∀ k : Fin 3,
      (d - c.height) (p + u (k : ℕ)) = (d - c.height) p := by
    intro p hp k
    simp only [Pi.sub_apply, hS p hp k, height_edges_vanish c S hcS p hp k]
  rw [edgeNorm_eq_sum d S hS, edgeNorm_eq_sum (d - c.height) S hsub]
  have himp := Finset.sum_le_sum (s := S) (fun p _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => c.edge_improvement hnd d p k))
  have hs : (∑ p ∈ S, ∑ k : Fin 3, ∑ i : Fin c.darts.length,
      edgeWeight d p k c.darts[i]) = ∑ i : Fin c.darts.length, vote d c.darts[i] := by
    calc
      _ = ∑ p ∈ S, ∑ i : Fin c.darts.length, ∑ k : Fin 3,
          edgeWeight d p k c.darts[i] := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
      _ = ∑ i : Fin c.darts.length, ∑ p ∈ S, ∑ k : Fin 3,
          edgeWeight d p k c.darts[i] := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact sum_vertices_edgeWeight d S c.darts[i] (hcS _ (List.getElem_mem i.isLt))
  rw [hs, sum_vote] at himp
  simp only [Finset.sum_sub_distrib] at himp
  lia

end TriGrid.ClosedWalk
