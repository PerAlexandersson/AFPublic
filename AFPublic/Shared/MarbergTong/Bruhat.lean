module

public import AFPublic.Shared.MarbergTong.Keys

/-!
# The right factor and the sorted key

All positions and labels are zero-based. Use the prefix rank matrix
q w p k = number of i < p with w i < k. In these coordinates the Bruhat
order is reversed. We prove the increasing completion criterion and
the action of a reduced word, including compression of the key alphabet.
-/
@[expose] public section
namespace MarbergTong

def q (w : Counts) (p k : Nat) := tally (fun j => decide (w j < k)) p

variable {a : Key} {w v e : Counts} {n i p k m t c : Nat}

theorem q_step : q w (p+1) k = q w p k + if w p < k then 1 else 0 := by
  simp [q, tally]

theorem q_inc (w : Counts) (p : Nat) : Increasing (q w p) := by
  intro i j hij
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    rw [q_step, q_step]
    split <;> split <;> lia

theorem q_rows {e : Counts} (hp : p ≤ n) : q e p t ≤ q e n t := by
  induction n with
  | zero => rw [show p = 0 by lia]; exact Nat.le_refl _
  | succ n ih =>
    by_cases h : p = n+1
    · rw [h]; exact Nat.le_refl _
    rw [q_step]
    have := ih (by lia)
    lia

theorem q_le : q w p k ≤ p := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih => rw [q_step]; split <;> lia

theorem q_self : q id p k = min k p := by
  induction p with
  | zero => change 0 = _; lia
  | succ p ih => rw [q_step, ih]; simp only [id]; split <;> lia

theorem q_eq (h : ∀ j, j < p → (w j < k ↔ v j < t)) : q w p k = q v p t := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [q_step, q_step, ih (fun j hj => h j (by lia))]
    simp only [h p (by lia)]

/-- A permutation has each of the labels 0,...,n-1 once. -/
def Perm (n : Nat) (w : Counts) : Prop := ∀ k, k ≤ n → q w n k = k

theorem Perm.slope (h : Perm n w) (hp : p ≤ n) (hi : i ≤ k) (hk : k ≤ n) :
    q w p k + i ≤ q w p i + k := by
  have aux (r : Nat) (hr : p ≤ r) : q w p k + q w r i ≤ q w p i + q w r k := by
    induction r with
    | zero => rw [show p = 0 by lia]; exact Nat.le_refl _
    | succ r ih =>
      by_cases he : p = r+1
      · rw [he]; lia
      rw [q_step, q_step]
      have := ih (by lia)
      split <;> split <;> lia
  have := aux n hp
  rw [h k hk, h i (by lia)] at this
  exact this

/-- Matching the ordered large outputs means exactly that, for each
threshold, the corresponding rows occupy the first positions under v. -/
def Matches (m n : Nat) (e v : Counts) : Prop :=
  ∀ i, i < n → ∀ t, t ≤ m → (v i < q e n t ↔ e i < t)

theorem matches_iff :
    Matches m n e v ↔ ∀ p, p ≤ n → ∀ t, t ≤ m → q v p (q e n t) = q e p t := by
  constructor
  · intro hm p hp t ht
    exact q_eq fun j hj => hm j (by lia) t ht
  · intro hf j hj t ht
    have eq := hf (j+1) hj t ht
    rw [q_step, q_step, hf j (by lia) t ht] at eq
    split at eq <;> split at eq <;> lia

/-- e j is the complement of the output label at row j. The large
outputs are exactly those with e j < m. The left factor can relabel
the rest. Thus the right factor v must match precisely these prefixes. -/
def Member (m n : Nat) (e w : Counts) : Prop :=
  ∃ v, Perm n v ∧ Matches m n e v ∧
    ∀ p, p ≤ n → ∀ k, k ≤ n → q w p k ≤ q v p k

/-- Complete the inverse permutation increasingly after the forced rows. -/
def complete (m n : Nat) (e : Counts) : Counts := fun j =>
  if e j < m then q e n (e j) else q e n m + j - q e j m

theorem present (h : i < n) (ht : e i < t) : q e n (e i) < q e n t := by
  induction n with
  | zero => lia
  | succ n ih =>
    rw [q_step, q_step]
    by_cases hi : i = n
    · subst n
      have := q_inc e i (e i) t (by lia)
      lia
    · have := ih (by lia)
      split <;> split <;> lia

theorem forced (hp : p ≤ n) (ht : t ≤ m) :
    q (complete m n e) p (q e n t) = q e p t := by
  apply q_eq
  intro j hj
  unfold complete
  split
  · constructor
    · intro h
      by_cases he : e j < t
      · exact he
      have := q_inc e n t (e j) (by lia)
      lia
    · exact present (by lia)
  · have := q_inc e n t m ht
    have := q_le (w := e) (p := j) (k := m)
    lia

theorem tail (hp : p ≤ n) (hk : q e n m ≤ k) :
    q (complete m n e) p k = min p (q e p m + (k - q e n m)) := by
  induction p with
  | zero => change 0 = _; lia
  | succ p ih =>
    rw [q_step, q_step, ih (by lia)]
    unfold complete
    by_cases h : e p < m
    · have := present (by lia : p < n) h
      simp only [ite_eq_left h, ite_eq_left (show q e n (e p) < k by lia)]
      lia
    · simp only [ite_eq_right h]
      have := q_le (w := e) (p := p) (k := m)
      split <;> lia

theorem all_cuts (h : ∀ t, t < m → q e n (t+1) ≤ q e n t + 1)
    (hk : k ≤ q e n m) : ∃ t, t ≤ m ∧ q e n t = k := by
  induction m with
  | zero =>
    have zero : q e n 0 = 0 := by
      clear h hk
      induction n with
      | zero => rfl
      | succ n ih => simp [q_step, ih]
    exact ⟨0, by lia, by lia⟩
  | succ m ih =>
    by_cases he : k ≤ q e n m
    · obtain ⟨t, ht, eq⟩ := ih (fun j hj => h j (by lia)) he
      exact ⟨t, by lia, eq⟩
    · have := h m (by lia)
      exact ⟨m+1, by lia, by lia⟩

theorem completion (hw : Perm n w) (h : ∀ t, t < m → q e n (t+1) ≤ q e n t + 1) :
    Member m n e w ↔ ∀ p, p ≤ n → ∀ t, t ≤ m → q w p (q e n t) ≤ q e p t := by
  constructor
  · rintro ⟨v, _, hf, hb⟩ p hp t ht
    rw [← matches_iff.mp hf p hp t ht]
    exact hb p hp _ q_le
  · intro test
    refine ⟨complete m n e, ?_, matches_iff.mpr (fun _ hp _ ht => forced hp ht), ?_⟩
    · intro k hk
      by_cases small : k ≤ q e n m
      · obtain ⟨t, ht, rfl⟩ := all_cuts h small
        exact forced (by lia) ht
      · rw [tail (by lia) (by lia)]
        lia
    · intro p hp k hk
      by_cases small : k ≤ q e n m
      · obtain ⟨t, ht, rfl⟩ := all_cuts h small
        rw [forced hp ht]
        exact test p hp t ht
      · rw [tail hp (by lia)]
        have := hw.slope hp (by lia : q e n m ≤ k) hk
        have := test p hp m (by lia)
        have := q_le (w := w) (p := p) (k := k)
        lia

def swap (w : Counts) (i : Nat) : Counts := fun j =>
  if j = i then w (i+1) else if j = i+1 then w i else w j

def sort (a : Key) (i : Nat) : Key := fun j =>
  if j = i then min (a i) (a (i+1)) else
  if j = i+1 then max (a i) (a (i+1)) else a j

/-- Read a reduced expression for w, sorting adjacent parts of a. -/
inductive Sorts (n : Nat) (a : Key) : Counts → Key → Prop
  | nil : Sorts n a id a
  | step {w b i} : Sorts n a w b → i+1 < n → w i < w (i+1) →
      Sorts n a (swap w i) (sort b i)

theorem q_other (h : p ≠ i+1) : q (swap w i) p k = q w p k := by
  induction p with
  | zero => rfl
  | succ p ih =>
    by_cases hp : p = i+1
    · subst p
      have eq : q (swap w i) i k = q w i k := by
        apply q_eq
        intro j hj
        simp [swap, show j ≠ i by lia, show j ≠ i+1 by lia]
      rw [q_step, q_step, q_step, q_step, eq]
      simp only [swap, ↓reduceIte, Nat.succ_ne_self]
      lia
    · rw [q_step, q_step, ih hp]
      simp [swap, show p ≠ i by lia, hp]

theorem q_swap (h : w i < w (i+1)) :
    q (swap w i) (i+1) k = max (q w i k) (q w (i+2) k - 1) := by
  rw [q_step, q_other (by lia), q_step, q_step]
  simp only [swap, ↓reduceIte]
  split <;> split <;> lia

theorem col_other (h : p ≠ i+1) : col (sort a i) c p = col a c p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    by_cases hp : p = i+1
    · subst p
      have eq : col (sort a i) c i = col a c i := by
        apply col_eq
        intro j hj
        simp [sort, show j ≠ i by lia, show j ≠ i+1 by lia]
      rw [col_step, col_step, col_step, col_step, eq]
      simp only [sort, ↓reduceIte, Nat.succ_ne_self]
      split <;> split <;> split <;> split <;> lia
    · rw [col_step, col_step, ih hp]
      simp [sort, show p ≠ i by lia, hp]

theorem col_sort :
    col (sort a i) c (i+1) = max (col a c i) (col a c (i+2) - 1) := by
  rw [col_step, col_other (by lia), col_step, col_step]
  simp only [sort, ↓reduceIte]
  split <;> split <;> split <;> lia

theorem Sorts.perm {b : Key} (h : Sorts n a w b) : Perm n w := by
  induction h with
  | nil => intro k hk; rw [q_self]; lia
  | step _ hi _ ih =>
    intro k hk
    rw [q_other (by lia), ih k hk]

theorem Sorts.transfer {b : Key} (h : Sorts n a w b) (hp : p ≤ n) :
    Transfer (col a c) (q w p) n (col b c p) := by
  induction h generalizing p with
  | nil =>
    rw [show q id p = (fun k => min k p) from funext (fun _ => q_self)]
    exact identity_cut n p hp (fun _ => col_inc a c _ _) (fun _ => col_slope)
  | @step w b i _ hi ha ih =>
    by_cases he : p = i+1
    · subst p
      rw [col_sort, show q (swap w i) (i+1) = _ from funext (fun k => q_swap (k := k) ha)]
      exact swap_cut (ih (p := i) (by lia)) (ih (p := i+2) (by lia))
    · rw [col_other he, show q (swap w i) p = q w p from funext (fun _ => q_other he)]
      exact ih hp

/-- Delete zero parts among the first m parts, retaining the relative
order. Equivalently, rank the letters of the key on its first column. -/
def pack (a : Key) : Nat → Key
  | 0 => fun _ => 0
  | m+1 => fun j => if j = col a 0 m then a m else pack a m j

theorem pack_zero (hj : col a 0 m ≤ i) : pack a m i = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [col_step] at hj
    simp only [pack]
    split
    · lia
    · apply ih; lia

theorem pack_col (ht : t ≤ m) : col (pack a m) c (col a 0 t) = col a c t := by
  induction m generalizing t with
  | zero => rw [show t = 0 by lia]; rfl
  | succ m ih =>
    have prev (r : Nat) (hr : r ≤ m) : col (pack a (m+1)) c (col a 0 r) = col a c r := by
      rw [← ih hr]
      apply col_eq
      intro j hj
      have := col_inc a 0 r m hr
      simp only [pack, ite_eq_right (show j ≠ col a 0 m by lia)]
    by_cases h : t = m+1
    · subst t
      rw [col_step, col_step (a := a) (c := c)]
      by_cases pos : 0 < a m
      · rw [ite_eq_left pos, col_step, prev m (by lia)]
        simp only [pack, ↓reduceIte]
      · simp only [ite_eq_right pos, Nat.add_zero, prev m (by lia),
          ite_eq_right (show ¬c < a m by lia)]
    · exact prev t (by lia)

theorem pack_const (hk : col a 0 m ≤ k) :
    col (pack a m) c k = col a c m := by
  induction k with
  | zero =>
    have := pack_col (a := a) (c := c) (t := m) (m := m) (by lia)
    rwa [show col a 0 m = 0 by lia] at this
  | succ k ih =>
    by_cases h : col a 0 m = k+1
    · rw [← h, pack_col (by lia)]
    · rw [col_step, pack_zero (by lia), ih (by lia)]
      simp

/-- Local tile equations for every colour threshold, with right edge e.
The count at cut p is the total less the number above the cut. -/
def Routes (D : Diagram) (n m : Nat) (e : Counts) : Prop :=
  ∀ t, t ≤ m → ∃ F, Grid D n t F ∧ ∀ p, p ≤ n → F p 0 + q e p t = q e n t

variable {D : Diagram} {g : Key}

theorem first_col (H : History D n m) (E : Routes D n m e) (ht : t ≤ m) :
    col (H.R 0) 0 t = q e n t := by
  obtain ⟨F, G, h⟩ := E t ht
  rw [H.first 0 (Nat.zero_le n) _ ht, ← exits G (Nat.zero_le n) ht]
  exact h 0 (Nat.zero_le n)

theorem test_cut (H : History D n m) (E : Routes D n m e) (hw : Perm n w) (hp : p ≤ n)
    (ht : t ≤ m) :
    q w p (q e n t) ≤ q e p t ↔
      ∀ c, col (H.R 0) c t + q w p (q e n t) ≤ q e n t + col (H.L 0) c p := by
  obtain ⟨F, G, h⟩ := E t ht
  have eq := h p hp
  have hr := rank H G hp ht (z := q e n t - q w p (q e n t))
  unfold Bound cut at hr
  constructor
  · intro test c
    have := hr.mpr (by lia) c
    lia
  · intro test
    have hq := q_rows (e := w) (t := q e n t) hp
    rw [hw _ q_le] at hq
    have := hr.mp (by
      intro c
      have := test c
      lia)
    lia

/-- The diagram test is the entrywise key bound, expressed by prefix
counts of nested columns. -/
def Below (l g : Key) (n : Nat) : Prop :=
  ∀ p, p ≤ n → ∀ c, col g c p ≤ col l c p

theorem criterion (H : History D n m) (E : Routes D n m e)
    (S : Sorts n (pack (H.R 0) m) w g) :
    Member m n e w ↔ Below (H.L 0) g n := by
  have jumps (t : Nat) (ht : t < m) : q e n (t+1) ≤ q e n t + 1 := by
    rw [← first_col H E ht, ← first_col H E (by lia : t ≤ m), col_step]
    split <;> lia
  rw [completion S.perm jumps]
  constructor
  · intro h p hp c
    apply (S.transfer (c := c) hp _).mp
    intro k hk
    by_cases small : k ≤ q e n m
    · obtain ⟨t, ht, rfl⟩ := all_cuts jumps small
      have hc := (test_cut H E S.perm hp ht).mp (h p hp t ht) c
      rw [← first_col H E ht, pack_col ht, first_col H E ht]
      exact hc
    · have hc := (test_cut H E S.perm hp (by lia : m ≤ m)).mp (h p hp m (by lia)) c
      have := S.perm.slope hp (by lia : q e n m ≤ k) hk
      have := first_col H E (by lia : m ≤ m)
      rw [pack_const (by lia)]
      lia
  · intro h p hp t ht
    apply (test_cut H E S.perm hp ht).mpr
    intro c
    have hc := (S.transfer hp _).mpr (h p hp c) (q e n t) q_le
    rw [← first_col H E ht, pack_col ht, first_col H E ht] at hc
    exact hc

end MarbergTong
