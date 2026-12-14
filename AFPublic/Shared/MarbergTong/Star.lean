module

public import AFPublic.Shared.MarbergTong.Grid

/-!
# The action on a column

The action of Shimozono–Yu, Def. 4.4, inserts x and removes the first
occupied position at or above x if there is one. We use its pointwise
description, which does not need a bound on the alphabet.
-/
@[expose] public section
namespace MarbergTong

def tally (b : Row) : Counts
  | 0 => 0
  | t+1 => tally b t + if b t then 1 else 0

theorem tally_inc (b : Row) : Increasing (tally b) := by
  intro i j
  induction j with
  | zero => intro; rw [show i = 0 by lia]; exact Nat.le_refl _
  | succ j ih =>
    intro h
    by_cases hj : i = j+1
    · rw [hj]; exact Nat.le_refl _
    rw [tally]
    have := ih (by lia)
    lia

/-- Position j > x survives if there was already an occupied position
in [x,j). The first occupied position is exactly the one displaced. -/
def star (b : Row) (x : Nat) : Row := fun j =>
  if j < x then b j else if j = x then true else
  b j && decide (tally b x < tally b j)

theorem tally_star (b : Row) (x : Nat) : tally (star b x) = hit x (tally b) := by
  funext t
  induction t with
  | zero => simp [tally, hit]
  | succ t ih =>
    rw [tally, ih]
    by_cases h : t < x
    · simp [star, hit, h, show ¬x < t+1 by lia, show ¬x < t by lia, tally]
    by_cases e : t = x
    · subst t
      simp only [star, hit, Nat.lt_irrefl, ite_false, ite_true, Nat.lt_succ_self, tally]
      lia
    · have := tally_inc b x t (by lia)
      simp only [star, hit, ite_eq_right h, ite_eq_right e, Bool.and_eq_true,
        decide_eq_true_eq, tally, ite_eq_left (show x < t by lia),
        ite_eq_left (show x < t+1 by lia)]
      cases hbt : b t <;> simp only [Bool.false_eq_true, false_and, true_and,
        ite_true, ite_false] <;> lia

def actRow (b : Row) : Nat → Row → Row
  | 0, u => u
  | m + 1, u => actRow b m (if b m then star u m else u)

def action (D : Diagram) (m : Nat) : Nat → Nat → Row → Row
  | _, 0, u => u
  | p, k + 1, u => action D m (p+1) k (actRow (D p) m u)

theorem tally_actRow (b : Row) (m : Nat) (u : Row) :
    tally (actRow b m u) = scan b m (tally u) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [actRow, ih, scan]
    split <;> simp only [tally_star]

theorem tally_action (D : Diagram) (m p k : Nat) (u : Row) :
    tally (action D m p k u) = sweep D m p k (tally u) := by
  induction k generalizing p u with
  | zero => rfl
  | succ k ih => rw [action, ih, sweep, tally_actRow]

theorem tally_empty : tally (fun _ => false) = fun _ => 0 := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [tally, ih]

end MarbergTong
