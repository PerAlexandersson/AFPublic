module

public import AFPublic.Shared.MarbergTong.Pipes

/-!
# Existence and independence of the sorting expression

We encode permutations by natural-valued functions fixing all indices
outside the alphabet. The sum of the prefix sums decreases when a descent
is removed. The prefix transfer formula gives uniqueness directly.
-/
@[expose] public section
namespace MarbergTong

def Symmetric (n : Nat) (w : Counts) : Prop :=
  Perm n w ∧ ∀ j, n ≤ j → w j = j

variable {i n k : Nat} {w : Counts} {a b d : Key}

def total (w : Counts) : Nat → Nat
  | 0 => 0
  | p+1 => total w p + w p

theorem total_swap (h : k ≠ i+1) : total (swap w i) k = total w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k = i+1
    · subst k
      have eq : total (swap w i) i = total w i := by
        suffices ∀ j, j ≤ i → total (swap w i) j = total w j from this i (by lia)
        intro j
        induction j with
        | zero => intro; rfl
        | succ j ih =>
          intro hj
          rw [total, total, ih (by lia)]
          simp [swap, show j ≠ i by lia, show j ≠ i+1 by lia]
      rw [total, total, total, total, eq]
      simp only [swap, ↓reduceIte, Nat.succ_ne_self]
      lia
    · rw [total, total, ih hk]
      simp [swap, show k ≠ i by lia, hk]

theorem decreases (hi : i+1 < n) (ha : w (i+1) < w i) :
    total (total (swap w i)) n < total (total w) n := by
  have eq : total (total (swap w i)) (i+1) = total (total w) (i+1) := by
    suffices ∀ j, j ≤ i+1 → total (total (swap w i)) j = total (total w) j from
      this _ (by lia)
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hj
      rw [total, total, ih (by lia), total_swap (by lia)]
  induction n with
  | zero => lia
  | succ n ih =>
    rw [total, total]
    by_cases hn : n = i+1
    · subst n
      rw [eq, total, total, total_swap (by lia)]
      simp only [swap, ↓reduceIte]
      have h : total w (i+1) = total w i + w i := rfl
      lia
    · rw [total_swap hn]
      have := ih (by lia)
      lia

theorem sorted_id (h : Symmetric n w) (hs : ∀ i, i+1 < n → w i ≤ w (i+1)) :
    w = id := by
  have mono (i j : Nat) (hij : i ≤ j) (hj : j < n) : w i ≤ w j := by
    induction j with
    | zero => rw [show i = 0 by lia]; exact Nat.le_refl _
    | succ j ih =>
      by_cases he : i = j+1
      · rw [he]; exact Nat.le_refl _
      exact Nat.le_trans (ih (by lia) (by lia)) (hs j hj)
  funext i
  change w i = i
  by_cases hn : i < n
  case neg => exact h.2 i (by lia)
  have hlo : i ≤ w i := by
    by_cases low : w i < i
    · have he : q w (i+1) i = i+1 := by
        have eq : q w (i+1) i = q id (i+1) (i+1) := by
          apply q_eq
          intro j hj
          have := mono j i (by lia) hn
          simp only [id]
          lia
        rw [eq, q_self]; lia
      have := q_rows (e := w) (t := i) hn
      rw [h.1 i (by lia)] at this
      lia
    · lia
  by_cases he : w i = i
  · exact he
  have aux (r : Nat) (hr : i ≤ r) (rn : r ≤ n) : q w r (i+1) ≤ i := by
    induction r with
    | zero => change 0 ≤ i; lia
    | succ r ih =>
      by_cases eq : i = r+1
      · rw [← eq]; exact q_le
      have := mono i r (by lia) rn
      rw [q_step, ite_eq_right (by lia), Nat.add_zero]
      exact ih (by lia) (by lia)
  have := aux n (by lia) (by lia)
  rw [h.1 _ hn] at this
  lia

theorem reduced {w : Counts} (h : Symmetric n w) (a : Key) : ∃ b, Sorts n a w b := by
  by_cases hs : ∀ i, i+1 < n → w i ≤ w (i+1)
  · rw [sorted_id h hs]
    exact ⟨_, .nil⟩
  have hd : ∃ i, i+1 < n ∧ w (i+1) < w i := by
    apply Classical.byContradiction
    intro he
    exact hs fun j hj => Nat.le_of_not_gt fun hlt => he ⟨j, hj, hlt⟩
  obtain ⟨j, hj, hlt⟩ := hd
  have hs' : Symmetric n (swap w j) := by
    constructor
    · intro k hk
      rw [q_other (by lia), h.1 k hk]
    · intro k hk
      simp only [swap, h.2 k hk]
      split <;> lia
  obtain ⟨b, hb⟩ := reduced hs' a
  have ha : swap w j j < swap w j (j+1) := by simpa [swap] using hlt
  have eq : swap (swap w j) j = w := by
    funext k
    by_cases h0 : k = j
    · subst k; simp [swap]
    by_cases h1 : k = j+1
    · subst k; simp [swap]
    simp [swap, h0, h1]
  exact ⟨_, eq ▸ hb.step hj ha⟩
termination_by total (total w) n
decreasing_by exact decreases hj hlt

theorem Sorts.support {a g : Key} (s : Sorts n a w g) (j : Nat) (hj : n ≤ j) :
    g j = a j := by
  induction s with
  | nil => rfl
  | step _ hi _ ih =>
    unfold sort
    split <;> lia

theorem Sorts.unique (h : Sorts n a w b) (g : Sorts n a w d) : b = d := by
  have eq (p c : Nat) (hp : p ≤ n) : col b c p = col d c p :=
    Nat.le_antisymm ((h.transfer hp _).mp ((g.transfer hp _).mpr (Nat.le_refl _)))
      ((g.transfer hp _).mp ((h.transfer hp _).mpr (Nat.le_refl _)))
  funext j
  by_cases hj : j < n
  · have cmp (c : Nat) : c < b j ↔ c < d j := by
      have he := eq (j+1) c hj
      rw [col_step, col_step, eq j c (by lia)] at he
      split at he <;> split at he <;> lia
    have := cmp (b j)
    have := cmp (d j)
    lia
  · rw [h.support j (by lia), g.support j (by lia)]

end MarbergTong
