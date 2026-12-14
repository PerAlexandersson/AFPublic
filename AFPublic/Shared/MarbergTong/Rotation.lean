module

public import AFPublic.Shared.MarbergTong.Grid

/-!
# Rotation of rectangular square root crystals

We use the tensor rule (2.1) of Marberg–Tong, arXiv:2501.16640.
A tensor interval [a,b) is read in decreasing column order. Its left
factor is [c,b) and its right factor is [a,c). A true direction denotes
lowering. No choice of parenthesization is needed.
-/
@[expose] public section
namespace MarbergTong

def mirror (n j : Nat) : Nat := if j < n then n-1-j else j

theorem mirror_twice (n j : Nat) : mirror n (mirror n j) = j := by
  unfold mirror
  split <;> lia

def turn (n m : Nat) (D : Diagram) : Diagram :=
  fun i j => D (mirror n i) (mirror m j)

theorem turn_twice (n m : Nat) (D : Diagram) : turn n m (turn n m D) = D := by
  funext i j
  simp [turn, mirror_twice]

/-- Number of steps in one direction in a single factor. -/
def steps (fromBit toBit : Bool) : Nat := if fromBit then (if toBit then 1 else 2) else 0

/-- At each factor we retain the two string lengths ε and φ. -/
inductive Lengths (D : Diagram) (i : Nat) : Nat → Nat → Nat → Nat → Prop
  | one (j : Nat) : Lengths D i j (j+1) (steps (D (i+1) j) (D i j))
      (steps (D i j) (D (i+1) j))
  | join {a b c u v x y} : Lengths D i c b u v → Lengths D i a c x y →
      Lengths D i a b (x + (u-y)) (v + (y-u))

def chooseLeft (lower : Bool) (u y : Nat) : Prop :=
  if lower then y ≤ u else y < u

/-- Which factor the tensor rule selects. A zero move is excluded
separately by the single-factor condition in Move. -/
inductive Select (D : Diagram) (i : Nat) (lower : Bool) : Nat → Nat → Nat → Prop
  | one (j : Nat) : Select D i lower j (j+1) j
  | left {a b c u v x y j} : Lengths D i c b u v → Lengths D i a c x y →
      chooseLeft lower u y → Select D i lower c b j → Select D i lower a b j
  | right {a b c u v x y j} : Lengths D i c b u v → Lengths D i a c x y →
      ¬ chooseLeft lower u y → Select D i lower a c j → Select D i lower a b j

variable {n m i j a b u v : Nat} {D E : Diagram} {lower : Bool}

theorem Lengths.lt (h : Lengths D i a b u v) : a < b := by
  induction h with
  | one => lia
  | join _ _ ih ig => lia

theorem flip_rows (hi : i+1 < n) :
    mirror n (n-2-i) = i+1 ∧ mirror n (n-2-i+1) = i := by
  unfold mirror
  split <;> split <;> lia

theorem Lengths.rotate (h : Lengths D i a b u v) (hi : i+1 < n) (hb : b ≤ m) :
    Lengths (turn n m D) (n-2-i) (m-b) (m-a) v u := by
  induction h with
  | one j =>
    have H := @Lengths.one (turn n m D) (n-2-i) (m-(j+1))
    have hj : mirror m (m-(j+1)) = j := by unfold mirror; split <;> lia
    rw [show m-(j+1)+1 = m-j by lia] at H
    simpa only [turn, hj, (flip_rows hi).1, (flip_rows hi).2] using H
  | join h _ ih ig =>
    have := h.lt
    exact Lengths.join (ig (by lia)) (ih hb)

theorem Select.rotate (h : Select D i lower a b j) (hi : i+1 < n) (hb : b ≤ m) :
    Select (turn n m D) (n-2-i) (!lower) (m-b) (m-a) (mirror m j) := by
  induction h with
  | one j =>
    have H := @Select.one (turn n m D) (n-2-i) (!lower) (mirror m j)
    rw [show mirror m j + 1 = m-j by unfold mirror; split <;> lia,
      show mirror m j = m-(j+1) by unfold mirror; split <;> lia] at H
    rw [show mirror m j = m-(j+1) by unfold mirror; split <;> lia]
    exact H
  | left h g test _ ih =>
    have := h.lt
    refine Select.right (g.rotate hi (by lia)) (h.rotate hi hb) ?_ (ih hb)
    cases lower <;> simp [chooseLeft] at * <;> lia
  | right h g test _ ih =>
    have := h.lt
    refine Select.left (g.rotate hi (by lia)) (h.rotate hi hb) ?_ (ih (by lia))
    cases lower <;> simp [chooseLeft] at * <;> lia

def single (a b c d : Bool) : Prop :=
  a = true ∧ d = true ∧ c = !b

def localMove (lower a b c d : Bool) : Prop :=
  if lower then single a b c d else single b a d c

/-- The selected factor changes from 10 to 11 or from 11 to 01
under lowering, and conversely under raising. -/
def Move (n m : Nat) (D E : Diagram) : Prop :=
  ∃ i j lower, i+1 < n ∧ Select D i lower 0 m j ∧
    localMove lower (D i j) (D (i+1) j) (E i j) (E (i+1) j) ∧
    ∀ r s, (r ≠ i ∧ r ≠ i+1) ∨ s ≠ j → D r s = E r s

theorem Move.rotate (h : Move n m D E) : Move n m (turn n m D) (turn n m E) := by
  obtain ⟨i, j, l, hi, sel, loc, eq⟩ := h
  refine ⟨n-2-i, mirror m j, !l, by lia, ?_, ?_, ?_⟩
  · simpa only [Nat.sub_self, Nat.sub_zero] using sel.rotate hi (Nat.le_refl m)
  · simp only [turn, mirror_twice, (flip_rows hi).1, (flip_rows hi).2]
    cases l <;> exact loc
  · intro r s h
    apply eq
    by_cases hs : mirror m s = j
    · have hsj : s = mirror m j := by rw [← hs, mirror_twice]
      left
      unfold mirror
      split <;> lia
    · exact Or.inr hs

def Full (n m : Nat) (C : Diagram → Prop) : Prop :=
  ∀ D E, C D → Move n m D E → C E

theorem Full.rotate {C : Diagram → Prop} (h : Full n m C) :
    Full n m (fun D => C (turn n m D)) := by
  intro D E hD hDE
  exact h _ _ hD hDE.rotate

end MarbergTong
