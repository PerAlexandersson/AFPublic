module

public import AFPublic.Shared.MarbergTong.Bruhat

/-!
# Computing the right edge

Store a label j by its complement m+n-j. The crossing sends the larger
complement to the right. A bump sends the lower input to the right.
-/
@[expose] public section
namespace MarbergTong

/-- Pair of outputs (right, top). Boundary values outside the grid
are used only on the edge facing the grid. -/
def wire (D : Diagram) (n m p s : Nat) : Nat × Nat :=
  if p < n ∧ s < m then
    let a := (wire D n m p (s+1)).1
    let b := (wire D n m (p+1) s).2
    if D p s then (b, a) else (max a b, min a b)
  else (m + (n-1-p), s)
termination_by (n-p) + (m-s)
decreasing_by all_goals lia

variable {D : Diagram} {n m t p s : Nat}

def edge (D : Diagram) (n m : Nat) : Counts := fun p => (wire D n m p 0).1

theorem wire_ge (hp : p ≤ n) (hs : s ≤ m) :
    s ≤ (wire D n m p s).1 ∧ s ≤ (wire D n m p s).2 := by
  suffices ∀ k i j, i ≤ n → j ≤ m → n-i + (m-j) ≤ k →
      j ≤ (wire D n m i j).1 ∧ j ≤ (wire D n m i j).2 from
    this _ p s hp hs (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro i j _ _ _
    rw [wire, ite_eq_right (by lia)]
    simp only
    lia
  | succ k ih =>
    intro i j hi hj hk
    rw [wire]
    split
    · have ha := (ih i (j+1) hi (by lia) (by lia)).1
      have hb := (ih (i+1) j (by lia) hj (by lia)).2
      dsimp only
      split <;> simp only <;> lia
    · simp only
      lia

def bit (t a : Nat) := if a < t then 1 else 0

def flow (D : Diagram) (n m t p s : Nat) :=
  let v := fun i => (wire D n m i s).1
  q v n t - q v p t

theorem flow_row (hp : p < n) :
    flow D n m t p s = flow D n m t (p+1) s + bit t (wire D n m p s).1 := by
  let v := fun i => (wire D n m i s).1
  have h := q_rows (e := v) (t := t) hp
  change q v n t - q v p t = q v n t - q v (p+1) t + bit t (v p)
  unfold bit
  rw [q_step] at h ⊢
  lia

theorem flow_side (ht : t ≤ m) (hp : p ≤ n) : flow D n m t p t = 0 := by
  let v := fun i => (wire D n m i t).1
  have hz (r : Nat) (hr : r ≤ n) : q v r t = 0 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have h : t ≤ v r := (wire_ge (by lia : r ≤ n) ht).1
      rw [q_step, ih (by lia), ite_eq_right (by lia)]
  change q v n t - q v p t = 0
  rw [hz n (by lia), hz p hp]

theorem conserve (hp : p ≤ n) (hs : s < t) (ht : t ≤ m) :
    flow D n m t p s + bit t (wire D n m p s).2 = flow D n m t p (s+1) + 1 := by
  suffices ∀ k i, i+k = n →
      flow D n m t i s + bit t (wire D n m i s).2 = flow D n m t i (s+1) + 1 from
    this (n-p) p (by lia)
  intro k
  induction k with
  | zero =>
    intro i h
    rw [show i = n by lia, wire, ite_eq_right (by lia)]
    simp [flow, bit, hs]
  | succ k ih =>
    intro i h
    have := ih (i+1) (by lia)
    rw [flow_row (by lia : i < n), flow_row (s := s+1) (by lia : i < n)]
    rw [wire, ite_eq_left (by lia)]
    unfold bit at *
    dsimp only
    split <;> dsimp only <;> lia

theorem routes (D : Diagram) (n m : Nat) : Routes D n m (edge D n m) := by
  intro t ht
  refine ⟨flow D n m t, ⟨?_, fun _ hp => flow_side ht hp, ?_⟩, ?_⟩
  · intro s _
    simp [flow]
  · intro p hp s hs
    have lo := conserve (D := D) hp hs ht
    have side := flow_row (D := D) (m := m) (s := s+1) (t := t) hp
    have hr := flow_row (D := D) (m := m) (s := s) (t := t) hp
    rw [wire, ite_eq_left (by lia)] at hr
    unfold bit at *
    dsimp only at hr
    constructor
    · lia
    · lia
    · cases h : D p s <;> rw [h] at hr <;> simp only [Bool.false_eq_true,
        ite_true, ite_false] at hr ⊢ <;> lia
  · intro p hp
    exact Nat.sub_add_cancel (q_rows (e := edge D n m) (t := t) hp)

theorem diagram_iff {w : Counts} {g : Key} (H : History D n m)
    (S : Sorts n (pack (H.R 0) m) w g) :
    Member m n (edge D n m) w ↔ Below (H.L 0) g n :=
  criterion H (routes D n m) S
end MarbergTong
