module

public import AFPublic.Shared.MarbergTong.Star

/-!
# Key updates and exit ranks

A key is encoded by its weight. Entry x occurs in the first a x columns.
The inductive rules below are the column changes of Shimozono–Yu,
arXiv:2106.13922, Lemmas 4.14, 4.15, 4.18 and 4.19.
-/
@[expose] public section
namespace MarbergTong

abbrev Key := Nat → Nat

def col (a : Key) (c : Nat) := tally (fun j => decide (c < a j))
def cut (a : Key) (t : Nat) : Counts := fun c => col a c t

variable {a b : Key} {c x y t p n m z : Nat}

theorem col_step : col a c (t+1) = col a c t + if c < a t then 1 else 0 := by
  simp [col, tally]

theorem col_zero : col a c 0 = 0 := rfl

theorem col_sub {i j : Nat} (h : i ≤ j) : col a j t ≤ col a i t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [col_step, col_step]
    split <;> split <;> lia

theorem col_inc (a : Key) (c : Nat) : Increasing (col a c) := by
  exact tally_inc _

theorem col_slope {i j : Nat} (h : i ≤ j) : col a c j + i ≤ j + col a c i := by
  induction j with
  | zero => lia
  | succ j ih =>
    by_cases hj : i = j+1
    · rw [hj]; lia
    rw [col_step]
    have := ih (by lia)
    split <;> lia

theorem col_eq (h : ∀ i, i < t → (c < a i ↔ c < b i)) : col a c t = col b c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [col_step, col_step, ih (fun i hi => h i (by lia))]
    simp only [h t (by lia)]

def add (a : Key) (x : Nat) : Key := fun j => if j = x then a j + 1 else a j

theorem col_add :
    col (add a x) c t = col a c t + if c = a x ∧ x < t then 1 else 0 := by
  induction t with
  | zero => simp [col_zero]
  | succ t ih =>
    rw [col_step, col_step, ih]
    by_cases h : t = x
    · subst t
      simp only [add, ↓reduceIte]
      split <;> split <;> split <;> split <;> lia
    · simp only [add, ite_eq_right h]
      simp only [show (x < t + 1) = (x < t) by apply propext; lia]
      lia

/-- Adding a box in column c puts x in the right key and y in the left key.
The first new entry is least among the entries of its new multiplicity.
For c > 0 the second is least among those of its old multiplicity. -/
structure Box (i : Nat) (r l : Key) (c x y : Nat) : Prop where
  right : r x = c
  left : l y = c
  leastR : ∀ j, j < x → r j ≠ c + 1
  leastL : c = 0 ∧ y = i ∨ 0 < c ∧ ∀ j, j < y → l j ≠ c

/-- Contractions do not change either key, hence can be omitted. -/
inductive RowSteps (i : Nat) : Key → Key → Key → Key → Prop
  | refl (r l : Key) : RowSteps i r l r l
  | step {r l a b : Key} {c x y : Nat} :
      RowSteps i r l a b → Box i a b c x y →
      RowSteps i r l (add a x) (add b y)

theorem Box.growth {i : Nat} (h : Box i a b c x y) (hi : i < p) (t : Nat) :
    Growth (cut a t) (cut b p) (cut (add a x) t) (cut (add b y) p) c := by
  unfold cut
  constructor
  · intro j hj
    simp [col_add, h.right, h.left, hj]
  · rw [col_add]
    split <;> lia
  · rw [col_add]
    split <;> lia
  · intro j; exact col_sub (by lia)
  · intro j; exact col_sub (by lia)
  · rw [col_add, h.left]
    intro he
    have low : p ≤ y := by split at he <;> lia
    obtain (⟨_, _⟩ | ⟨hc, hm⟩) := h.leastL
    · lia
    refine ⟨c-1, by lia, ?_⟩
    clear he hi
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [col_step, col_step, ih (by lia)]
      have := hm p (by lia)
      split <;> split <;> lia
  · rw [col_add, h.right]
    intro he
    have low : t ≤ x := by split at he <;> lia
    rw [col_add, h.right]
    simp only [show ¬x < t by lia, and_false, ite_false, Nat.add_zero]
    clear he
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [col_step, col_step, ih (by lia)]
      have := h.leastR t (by lia)
      split <;> split <;> lia

theorem RowSteps.invariant {i : Nat} {r l : Key} (h : RowSteps i r l a b)
    (hi : i < p) :
    Bound (cut a t) (cut b p) z ↔ Bound (cut r t) (cut l p) z := by
  induction h with
  | refl => exact Iff.rfl
  | step _ box ih => exact (growth_iff (box.growth hi t)).trans ih

/-- Data from decreasing insertion at each row boundary.
The rows already processed at i have indices ≥ i. The first-column
identity is the star action of the reverse word (Shimozono–Yu,
Prop. 2.18, Lemma 4.8 and Def. 4.10). -/
structure History (D : Diagram) (n m : Nat) where
  R : Nat → Key
  L : Nat → Key
  column : ∀ i, i ≤ n → ∀ j, j < m →
    (0 < R i j ↔ action D m i (n-i) (fun _ => false) j = true)
  empty : ∀ j, L n j = 0
  rows : ∀ i, i < n → RowSteps i (R (i+1)) (L (i+1)) (R i) (L i)

variable {D : Diagram} {F : Nat → Counts}

theorem History.first (H : History D n m) (i : Nat) (hi : i ≤ n) (t : Nat) (ht : t ≤ m) :
    col (H.R i) 0 t = sweep D m i (n-i) (fun _ => 0) t := by
  rw [← tally_empty, ← tally_action]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [col_step, tally, ih (by lia)]
    simp only [H.column i hi t ht]

theorem RowSteps.zero_before {i j : Nat} {r l : Key} (h : RowSteps i r l a b)
    (hj : j < i) (hz : l j = 0) : b j = 0 := by
  induction h with
  | refl => exact hz
  | @step a b c x y _ box ih =>
    have hy : j ≠ y := by
      intro he
      subst y
      have := box.left
      have := box.leastL
      lia
    rw [add, ite_eq_right hy, ih]

theorem History.initial (H : History D n m) (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j < i) :
    H.L i j = 0 := by
  suffices ∀ k r, r+k = n → j < r → H.L r j = 0 from this (n-i) i (by lia) hj
  intro k
  induction k with
  | zero =>
    intro r hr _
    rw [show r = n by lia, H.empty]
  | succ k ih =>
    intro r hr h
    exact (H.rows r (by lia)).zero_before h (ih (r+1) (by lia) (by lia))

theorem rank (H : History D n m) (G : Grid D n t F) (hp : p ≤ n) (ht : t ≤ m) :
    Bound (cut (H.R 0) t) (cut (H.L 0) p) z ↔ F p 0 ≤ z := by
  have inv (i : Nat) (hi : i ≤ p) :
      Bound (cut (H.R 0) t) (cut (H.L 0) p) z ↔
      Bound (cut (H.R i) t) (cut (H.L i) p) z := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      exact (ih (by lia)).trans ((H.rows i (by lia)).invariant hi)
  have empty (c : Nat) : cut (H.L p) p c = 0 := by
    suffices ∀ q, q ≤ p → col (H.L p) c q = 0 from this p (by lia)
    intro q
    induction q with
    | zero => intro; rfl
    | succ q ih =>
      intro hq
      rw [col_step, ih (by lia), H.initial p hp q hq]
      simp
  rw [inv p (by lia), exits G hp ht, ← H.first p hp t ht]
  constructor
  · intro hb
    have := hb 0
    rw [empty, Nat.zero_add] at this
    exact this
  · intro h c
    rw [empty, Nat.zero_add]
    exact Nat.le_trans (col_sub (Nat.zero_le c)) h

end MarbergTong
