/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.GelfandTsetlin.Box
public import AFPublic.Shared.LatticePaths.FlaggedKostka

/-!
# Flagged tableaux are integral skew GT patterns

We use the row-multiset model `LatticePath.flaggedTableaux` of `Shared/LatticePaths/JacobiTrudi`
and the paper's letters `1, …, m` with flags `1 ≤ a_j`, `b_j ≤ m`.  A tableau `T` gives the array
`x (i, j) = μ_j + #{entries ≤ i in row j}` (`SkewGT.ofTableau`).  Conversely an integral array
gives row `j` with `x (i, j) - x (i - 1, j)` copies of the letter `i` (`SkewGT.toRow`).

Main results:

* `SkewGT.isPattern_ofTableau`, `SkewGT.inBox_flagBox_ofTableau`, `SkewGT.content_ofTableau`:
  the array of a flagged tableau is a pattern with the flag pins, and its content is the
  tableau's content;
* `SkewGT.equivFlaggedTableaux`: integral patterns with the flag pins correspond bijectively to
  flagged tableaux;
* `SkewGT.card_polytope_int`: the number of integral points of the flagged polytope is the
  flagged skew Kostka number.

The key step is that strictly increasing columns are the interlacing inequalities
`μ_{j+1} + #{entries ≤ k in row j+1} ≤ μ_j + #{entries < k in row j}` for all `k`; this is
proved for sorted lists (`SkewGT.column_iff_count`).
-/

@[expose] public section

open Finset LatticePath

namespace SkewGT

/-! ### Sorted lists -/

section Sorted

/-- In a weakly increasing list and for a downward closed predicate `P`, the entry in position `i`
satisfies `P` iff fewer than `#{entries satisfying P}` entries come before it. -/
theorem pred_getElem_iff_lt_countP {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ x y, x ≤ y → P y → P x) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) : P l[i] ↔ i < l.countP (fun x => decide (P x)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have hzero : ¬ P a → l.countP (fun x => decide (P x)) = 0 := fun ha =>
      List.countP_eq_zero.2 fun y hy hPy => ha (hP a y (hl.1 y hy) (by simpa using hPy))
    rw [List.countP_cons]
    rcases i with _ | i
    · simp only [List.getElem_cons_zero]
      by_cases ha : P a
      · simp [ha]
      · simp [ha, hzero ha]
    · simp only [List.getElem_cons_succ]
      have hi' : i < l.length := by simpa using hi
      by_cases ha : P a
      · rw [ih hl.2 hi']
        simp [ha]
      · rw [hzero ha]
        simp only [ha, decide_false, Bool.false_eq_true, ite_false, add_zero]
        exact iff_of_false (fun h => ha (hP _ _ (hl.1 _ (List.getElem_mem hi')) h)) (by lia)

/-- Strict columns versus counting, for two weakly increasing rows `s` (above, starting in
column `p`) and `t` (below, starting in column `q ≤ p`). -/
theorem column_iff_count {s t : List ℕ} (hs : s.Pairwise (· ≤ ·)) (ht : t.Pairwise (· ≤ ·))
    {p q : ℕ} (hqp : q ≤ p) (hlen : q + t.length ≤ p + s.length) :
    (∀ c, p ≤ c → c < q + t.length → s.getD (c - p) 0 < t.getD (c - q) 0) ↔
      ∀ k, q + t.countP (fun x => decide (x ≤ k)) ≤ p + s.countP (fun x => decide (x < k)) := by
  constructor
  · intro h k
    by_contra hk
    push Not at hk
    have hC : s.countP (fun x => decide (x < k)) ≤ s.length := List.countP_le_length
    have hN : t.countP (fun x => decide (x ≤ k)) ≤ t.length := List.countP_le_length
    have hCs : s.countP (fun x => decide (x < k)) < s.length := by lia
    have hidx : p + s.countP (fun x => decide (x < k)) - q < t.length := by lia
    have h1 := h (p + s.countP (fun x => decide (x < k))) (by lia) (by lia)
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hCs,
      List.getD_eq_getElem _ _ hidx] at h1
    have h2 := mt (pred_getElem_iff_lt_countP (P := fun x => x < k)
      (fun _ _ h1 h2 => lt_of_le_of_lt h1 h2) hs hCs).1 (lt_irrefl _)
    have h3 := (pred_getElem_iff_lt_countP (P := fun x => x ≤ k)
      (fun _ _ h1 h2 => le_trans h1 h2) ht hidx).2 (by lia)
    lia
  · intro h c hc1 hc2
    have hidt : c - q < t.length := by lia
    have hids : c - p < s.length := by lia
    rw [List.getD_eq_getElem _ _ hids, List.getD_eq_getElem _ _ hidt]
    have hN := (pred_getElem_iff_lt_countP (P := fun x => x ≤ t[c - q])
      (fun _ _ h1 h2 => le_trans h1 h2) ht hidt).1 le_rfl
    have := h t[c - q]
    exact (pred_getElem_iff_lt_countP (P := fun x => x < t[c - q])
      (fun _ _ h1 h2 => lt_of_le_of_lt h1 h2) hs hids).2 (by lia)

end Sorted

/-! ### Counting entries of multisets -/

section Count

/-- `#{entries ≤ k}` of a multiset as a count of its sorted list. -/
theorem countP_eq_countP_sort (P : ℕ → Prop) [DecidablePred P] (s : Multiset ℕ) :
    s.countP P = (s.sort (· ≤ ·)).countP (fun x => decide (P x)) := by
  rw [← Multiset.coe_countP, Multiset.sort_eq]

/-- `#{entries ≤ k + 1} = #{entries ≤ k} + #{entries = k + 1}`. -/
theorem countP_le_succ (s : Multiset ℕ) (k : ℕ) :
    s.countP (· ≤ k + 1) = s.countP (· ≤ k) + s.count (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    split_ifs <;> lia

/-- `#{entries < k + 1} = #{entries ≤ k}`. -/
theorem countP_lt_succ (s : Multiset ℕ) (k : ℕ) :
    s.countP (· < k + 1) = s.countP (· ≤ k) :=
  Multiset.countP_congr rfl fun _ _ => propext Nat.lt_succ_iff

/-- No entries are `≤ k` when all entries exceed `k`. -/
theorem countP_le_eq_zero {s : Multiset ℕ} {k : ℕ} (h : ∀ y ∈ s, k < y) :
    s.countP (· ≤ k) = 0 :=
  Multiset.countP_eq_zero.2 fun y hy hyk => absurd (h y hy) (not_lt.2 hyk)

/-- All entries are `≤ k` when every entry is. -/
theorem countP_le_eq_card {s : Multiset ℕ} {k : ℕ} (h : ∀ y ∈ s, y ≤ k) :
    s.countP (· ≤ k) = Multiset.card s :=
  Multiset.countP_eq_card.2 h

end Count

variable {m r : ℕ}

/-! ### From tableaux to patterns -/

section OfTableau

variable {lam μ a b : Fin r → ℕ}

/-- The GT array `x (i, j) = μ_j + #{entries ≤ i in row j}` of a tableau. -/
def ofTableau (μ : Fin r → ℕ) (T : ∀ j : Fin r, Sym ℕ (lam j - μ j)) :
    Fin (m + 1) × Fin r → ℤ :=
  fun γ => ((μ γ.2 + (T γ.2 : Multiset ℕ).countP (· ≤ (γ.1 : ℕ)) : ℕ) : ℤ)

/-- Unfolding `SkewGT.ofTableau`. -/
theorem ofTableau_apply (T : ∀ j : Fin r, Sym ℕ (lam j - μ j)) (i : Fin (m + 1)) (j : Fin r) :
    ofTableau μ T (i, j) = μ j + (T j : Multiset ℕ).countP (· ≤ (i : ℕ)) := by
  simp [ofTableau]

/-- The content of the array of a tableau is the tableau's content (letters `1, …, m`). -/
theorem content_ofTableau (T : ∀ j : Fin r, Sym ℕ (lam j - μ j)) (i : Fin m) :
    content (ofTableau μ T) i = flaggedContent T (i + 1) := by
  rw [content, flaggedContent_apply, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ofTableau_apply, ofTableau_apply, Fin.val_succ, Fin.val_castSucc, countP_le_succ]
  push_cast
  ring

/-- Level `0` of the array of a tableau with entries at least `1`. -/
theorem ofTableau_zero (T : ∀ j : Fin r, Sym ℕ (lam j - μ j)) (h : ∀ j, ∀ y ∈ T j, 1 ≤ y)
    (j : Fin r) : ofTableau (m := m) μ T (0, j) = μ j := by
  rw [ofTableau_apply, Fin.val_zero, countP_le_eq_zero fun y hy => h j y (Sym.mem_coe.1 hy)]
  simp

/-- Level `m` of the array of a tableau with entries at most `m`. -/
theorem ofTableau_last (hμlam : μ ≤ lam) (T : ∀ j : Fin r, Sym ℕ (lam j - μ j))
    (h : ∀ j, ∀ y ∈ T j, y ≤ m) (j : Fin r) : ofTableau μ T (Fin.last m, j) = lam j := by
  rw [ofTableau_apply, Fin.val_last, countP_le_eq_card fun y hy => h j y (Sym.mem_coe.1 hy),
    Sym.card_coe]
  have := hμlam j
  push_cast [this]
  ring

/-- Columns of a tableau increase strictly iff the counting inequalities hold. -/
theorem column_iff_countP (hμlam : μ ≤ lam) (T : ∀ j : Fin r, Sym ℕ (lam j - μ j))
    {j j' : Fin r} (hμ : μ j' ≤ μ j) (hlam : lam j' ≤ lam j) :
    (∀ c < lam j', μ j ≤ c → c < lam j → μ j' ≤ c →
        ((T j : Multiset ℕ).sort (· ≤ ·)).getD (c - μ j) 0 <
          ((T j' : Multiset ℕ).sort (· ≤ ·)).getD (c - μ j') 0) ↔
      ∀ k, μ j' + (T j' : Multiset ℕ).countP (· ≤ k) ≤
        μ j + (T j : Multiset ℕ).countP (· < k) := by
  have hl : ∀ j, ((T j : Multiset ℕ).sort (· ≤ ·)).length = lam j - μ j := fun j => by
    rw [Multiset.length_sort, Sym.card_coe]
  have hj := hμlam j
  have hj' := hμlam j'
  simp only [countP_eq_countP_sort]
  rw [← column_iff_count (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) hμ
    (by rw [hl, hl]; lia)]
  rw [hl]
  constructor
  · intro h c hc1 hc2
    exact h c (by lia) hc1 (by lia) (by lia)
  · intro h c hc1 hc2 _ _
    exact h c hc2 (by lia)

/-- The array of a flagged tableau (flags `1 ≤ a_j`, `b_j ≤ m`) is a skew GT pattern. -/
theorem isPattern_ofTableau (hlam : Antitone lam) (hμ : Antitone μ) (hμlam : μ ≤ lam)
    (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) {T : ∀ j : Fin r, Sym ℕ (lam j - μ j)}
    (hT : T ∈ flaggedTableaux lam μ a b) :
    IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) (ofTableau (m := m) μ T) := by
  rw [mem_flaggedTableaux] at hT
  obtain ⟨hrows, hcols⟩ := hT
  refine ⟨ofTableau_zero T fun j y hy => (ha j).trans (hrows j y hy).1,
    ofTableau_last hμlam T fun j y hy => (hrows j y hy).2.trans (hb j), fun i j => ?_,
    fun i j j' hjj => ?_⟩
  · rw [ofTableau_apply, ofTableau_apply]
    rw [Fin.val_succ, Fin.val_castSucc, countP_le_succ]
    push_cast
    lia
  · have hle : j ≤ j' := Fin.le_def.2 (by lia)
    have key := (column_iff_countP hμlam T (hμ hle) (hlam hle)).1
      (fun c h1 h2 h3 h4 => hcols j j' hjj c h1 h2 h3 h4) ((i : ℕ) + 1)
    rw [countP_lt_succ] at key
    rw [ofTableau_apply, ofTableau_apply, Fin.val_succ, Fin.val_castSucc]
    exact_mod_cast key

/-- The array of a flagged tableau satisfies the flag pins. -/
theorem inBox_flagBox_ofTableau (hlam : Antitone lam) (hμ : Antitone μ) (hμlam : μ ≤ lam)
    (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) {T : ∀ j : Fin r, Sym ℕ (lam j - μ j)}
    (hT : T ∈ flaggedTableaux lam μ a b) :
    InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) (ofTableau (m := m) μ T) := by
  rw [inBox_flagBox_iff (isPattern_ofTableau hlam hμ hμlam ha hb hT)]
  rw [mem_flaggedTableaux] at hT
  refine ⟨fun i j hi => ?_, fun i j hi => ?_⟩
  · rw [ofTableau_apply, countP_le_eq_zero fun y hy => ?_]
    · simp
    · exact lt_of_lt_of_le hi (hT.1 j y (Sym.mem_coe.1 hy)).1
  · rw [ofTableau_apply, countP_le_eq_card fun y hy => (hT.1 j y (Sym.mem_coe.1 hy)).2.trans hi,
      Sym.card_coe]
    have := hμlam j
    push_cast [this]
    ring

end OfTableau

/-! ### From patterns to tableaux -/

section ToRow

/-- The level `min k m`. -/
def clampLevel (m k : ℕ) : Fin (m + 1) :=
  ⟨min k m, by lia⟩

/-- Row `j` of the tableau of an integral array: `x (i, j) - x (i - 1, j)` copies of the letter
`i`, for `1 ≤ i ≤ m`. -/
def toRow (x : Fin (m + 1) × Fin r → ℤ) (j : Fin r) : Multiset ℕ :=
  ∑ i : Fin m, Multiset.replicate (x (i.succ, j) - x (i.castSucc, j)).toNat ((i : ℕ) + 1)

/-- The entries of `SkewGT.toRow x j` are the letters `i + 1` with `x (i, j) < x (i + 1, j)`. -/
theorem mem_toRow {x : Fin (m + 1) × Fin r → ℤ} {j : Fin r} {y : ℕ} :
    y ∈ toRow x j ↔ ∃ i : Fin m, x (i.castSucc, j) < x (i.succ, j) ∧ y = i + 1 := by
  simp only [toRow, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_replicate, ne_eq,
    Int.toNat_eq_zero, not_le, sub_pos]

/-- Entries of `SkewGT.toRow` are letters in `1, …, m`. -/
theorem one_le_of_mem_toRow {x : Fin (m + 1) × Fin r → ℤ} {j : Fin r} {y : ℕ}
    (hy : y ∈ toRow x j) : 1 ≤ y ∧ y ≤ m := by
  obtain ⟨i, _, rfl⟩ := mem_toRow.1 hy
  have := i.isLt
  lia

/-- Multiplicity of the letter `k + 1` in `SkewGT.toRow x j`. -/
theorem count_toRow_succ (x : Fin (m + 1) × Fin r → ℤ) (j : Fin r) (k : ℕ) :
    (toRow x j).count (k + 1) = if h : k < m then
      (x ((⟨k, h⟩ : Fin m).succ, j) - x ((⟨k, h⟩ : Fin m).castSucc, j)).toNat else 0 := by
  rw [toRow, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  split_ifs with h
  · rw [sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right_iff.2 fun hik => absurd (Fin.ext (by simp only at hik ⊢; lia)) hi
    · simp
  · refine sum_eq_zero fun i _ => ite_eq_right_iff.2 fun hik => ?_
    have := i.isLt
    lia

/-- `μ_j + #{entries ≤ k in row j}` recovers the level `min k m` of a row-monotone array. -/
theorem countP_toRow {x : Fin (m + 1) × Fin r → ℤ} {j : Fin r}
    (hx : ∀ i : Fin m, x (i.castSucc, j) ≤ x (i.succ, j)) (k : ℕ) :
    ((toRow x j).countP (· ≤ k) : ℤ) = x (clampLevel m k, j) - x (0, j) := by
  induction k with
  | zero =>
    rw [countP_le_eq_zero fun y hy => (one_le_of_mem_toRow hy).1]
    have : clampLevel m 0 = 0 := Fin.ext (by simp [clampLevel])
    simp [this]
  | succ k ih =>
    rw [countP_le_succ, Nat.cast_add, ih, count_toRow_succ]
    split_ifs with h
    · have h1 : clampLevel m (k + 1) = (⟨k, h⟩ : Fin m).succ := Fin.ext (by simp [clampLevel]; lia)
      have h2 : clampLevel m k = (⟨k, h⟩ : Fin m).castSucc := Fin.ext (by simp [clampLevel]; lia)
      rw [h1, h2, Int.toNat_of_nonneg (sub_nonneg.2 (hx _))]
      ring
    · have h1 : clampLevel m (k + 1) = clampLevel m k := Fin.ext (by simp [clampLevel]; lia)
      rw [h1]
      simp

variable {lam μ a b : Fin r → ℕ}

/-- Row `j` of the tableau of a pattern has `λ_j - μ_j` entries. -/
theorem card_toRow {x : Fin (m + 1) × Fin r → ℤ}
    (hx : IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x) (j : Fin r) :
    Multiset.card (toRow x j) = lam j - μ j := by
  have h1 := countP_toRow (hx.le_succ · j) m
  have h2 : clampLevel m m = Fin.last m := Fin.ext (by simp [clampLevel])
  rw [countP_le_eq_card fun y hy => (one_le_of_mem_toRow hy).2, h2, hx.last_level,
    hx.zero_level] at h1
  have h3 := hx.le_lam j
  simp only [Nat.cast_le] at h3
  lia

/-- The tableau of an integral pattern. -/
def toTableau (x : Fin (m + 1) × Fin r → ℤ)
    (hx : IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x) :
    ∀ j : Fin r, Sym ℕ (lam j - μ j) :=
  fun j => ⟨toRow x j, card_toRow hx j⟩

/-- Unfolding `SkewGT.toTableau`. -/
theorem coe_toTableau (x : Fin (m + 1) × Fin r → ℤ)
    (hx : IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x) (j : Fin r) :
    (toTableau x hx j : Multiset ℕ) = toRow x j :=
  rfl

/-- The array of the tableau of a pattern is the pattern. -/
theorem ofTableau_toTableau {x : Fin (m + 1) × Fin r → ℤ}
    (hx : IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x) :
    ofTableau μ (toTableau x hx) = x := by
  funext ⟨i, j⟩
  rw [ofTableau_apply, coe_toTableau, countP_toRow (hx.le_succ · j),
    hx.zero_level]
  have : clampLevel m i = i := Fin.ext (by simp [clampLevel]; lia)
  rw [this]
  ring

/-- The tableau of the array of a flagged tableau is the tableau. -/
theorem toTableau_ofTableau (hμlam : μ ≤ lam) (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m)
    (hlam : Antitone lam) (hμ : Antitone μ) {T : ∀ j : Fin r, Sym ℕ (lam j - μ j)}
    (hT : T ∈ flaggedTableaux lam μ a b) :
    toTableau (ofTableau (m := m) μ T) (isPattern_ofTableau hlam hμ hμlam ha hb hT) = T := by
  rw [mem_flaggedTableaux] at hT
  funext j
  refine Sym.coe_injective (Multiset.ext.2 fun k => ?_)
  rw [coe_toTableau]
  rcases k with _ | k
  · rw [Multiset.count_eq_zero.2 fun hy => by have := (one_le_of_mem_toRow hy).1; lia,
      eq_comm, Multiset.count_eq_zero, Sym.mem_coe]
    intro hy
    have := (hT.1 j 0 hy).1
    have := ha j
    lia
  · rw [count_toRow_succ]
    split_ifs with h
    · rw [ofTableau_apply, ofTableau_apply, Fin.val_succ, Fin.val_castSucc, countP_le_succ]
      push_cast
      simp
    · rw [eq_comm, Multiset.count_eq_zero, Sym.mem_coe]
      intro hy
      have := (hT.1 j _ hy).2
      have := hb j
      lia

/-- The tableau of an integral pattern with the flag pins is a flagged tableau. -/
theorem toTableau_mem (hlam : Antitone lam) (hμ : Antitone μ) {x : Fin (m + 1) × Fin r → ℤ}
    (hx : IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x)
    (hbox : InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) x) :
    toTableau x hx ∈ flaggedTableaux lam μ a b := by
  have hμlam : μ ≤ lam := fun j => by exact_mod_cast hx.le_lam j
  rw [inBox_flagBox_iff hx] at hbox
  rw [mem_flaggedTableaux]
  refine ⟨fun j y hy => ?_, fun j j' hjj => ?_⟩
  · rw [← Sym.mem_coe, coe_toTableau, mem_toRow] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    constructor
    · by_contra h
      have h1 := hbox.1 i.succ j (by simp only [Fin.val_succ]; lia)
      have h2 := hbox.1 i.castSucc j (by simp only [Fin.val_castSucc]; lia)
      rw [h1, h2] at hi
      exact lt_irrefl _ hi
    · by_contra h
      have h1 := hbox.2 i.succ j (by simp only [Fin.val_succ]; lia)
      have h2 := hbox.2 i.castSucc j (by simp only [Fin.val_castSucc]; lia)
      rw [h1, h2] at hi
      exact lt_irrefl _ hi
  · have hle : j ≤ j' := Fin.le_def.2 (by lia)
    refine fun c h1 h2 h3 h4 =>
      (column_iff_countP hμlam (toTableau x hx) (hμ hle) (hlam hle)).2 (fun k => ?_) c h1 h2 h3 h4
    rcases k with _ | k
    · rw [coe_toTableau, coe_toTableau, countP_le_eq_zero fun y hy => (one_le_of_mem_toRow hy).1,
        Multiset.countP_eq_zero.2 fun y hy h => by have := (one_le_of_mem_toRow hy).1; lia]
      simpa using hμ hle
    · rw [countP_lt_succ, coe_toTableau, coe_toTableau]
      have e1 := countP_toRow (hx.le_succ · j) k
      have e2 := countP_toRow (hx.le_succ · j') (k + 1)
      rw [hx.zero_level] at e1 e2
      suffices x (clampLevel m (k + 1), j') ≤ x (clampLevel m k, j) by lia
      by_cases hk : k < m
      · have h1 : clampLevel m (k + 1) = (⟨k, hk⟩ : Fin m).succ :=
          Fin.ext (by simp [clampLevel]; lia)
        have h2 : clampLevel m k = (⟨k, hk⟩ : Fin m).castSucc :=
          Fin.ext (by simp [clampLevel]; lia)
        rw [h1, h2]
        exact hx.succ_le _ j j' hjj
      · have h1 : clampLevel m (k + 1) = Fin.last m := Fin.ext (by simp [clampLevel]; lia)
        have h2 : clampLevel m k = Fin.last m := Fin.ext (by simp [clampLevel]; lia)
        rw [h1, h2, hx.last_level, hx.last_level]
        exact_mod_cast hlam hle

end ToRow

/-! ### The bijection -/

section Equiv

variable {lam μ a b : Fin r → ℕ}

/-- **Flagged tableaux are integral GT patterns.**  For a skew shape `λ/μ` and row flags with
`1 ≤ a_j` and `b_j ≤ m`, integral skew GT patterns with `m` letters satisfying the flag pins
correspond bijectively to the flagged tableaux of `LatticePath.flaggedTableaux` (`PROOF.md`,
Section 1). -/
def equivFlaggedTableaux (hlam : Antitone lam) (hμ : Antitone μ) (hμlam : μ ≤ lam)
    (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) :
    {x : Fin (m + 1) × Fin r → ℤ // IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x ∧
      InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) x} ≃
      flaggedTableaux lam μ a b where
  toFun x := ⟨toTableau x.1 x.2.1, toTableau_mem hlam hμ x.2.1 x.2.2⟩
  invFun T := ⟨ofTableau μ T.1, isPattern_ofTableau hlam hμ hμlam ha hb T.2,
    inBox_flagBox_ofTableau hlam hμ hμlam ha hb T.2⟩
  left_inv x := Subtype.ext (ofTableau_toTableau x.2.1)
  right_inv T := Subtype.ext (toTableau_ofTableau hμlam ha hb hlam hμ T.2)

/-- The inverse of `SkewGT.equivFlaggedTableaux` is `SkewGT.ofTableau`. -/
theorem equivFlaggedTableaux_symm_apply (hlam : Antitone lam) (hμ : Antitone μ)
    (hμlam : μ ≤ lam) (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) (T : flaggedTableaux lam μ a b) :
    ((equivFlaggedTableaux hlam hμ hμlam ha hb).symm T).1 = ofTableau μ T.1 :=
  rfl

/-- The content of a pattern is the content of its tableau. -/
theorem content_eq_flaggedContent (hlam : Antitone lam) (hμ : Antitone μ) (hμlam : μ ≤ lam)
    (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m)
    (x : {x : Fin (m + 1) × Fin r → ℤ // IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x ∧
      InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) x}) (i : Fin m) :
    content x.1 i = flaggedContent (equivFlaggedTableaux hlam hμ hμlam ha hb x).1 (i + 1) := by
  conv_lhs => rw [← (equivFlaggedTableaux hlam hμ hμlam ha hb).symm_apply_apply x,
    equivFlaggedTableaux_symm_apply]
  exact content_ofTableau _ i

/-- A flagged tableau with `1 ≤ a_j`, `b_j ≤ m` has no entries `0` or `> m`. -/
theorem flaggedContent_eq_zero (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m)
    {T : ∀ j : Fin r, Sym ℕ (lam j - μ j)} (hT : T ∈ flaggedTableaux lam μ a b) {k : ℕ}
    (hk : k = 0 ∨ m < k) : flaggedContent T k = 0 := by
  rw [mem_flaggedTableaux] at hT
  rw [flaggedContent_apply]
  refine sum_eq_zero fun j _ => Multiset.count_eq_zero.2 fun hy => ?_
  have := hT.1 j k (Sym.mem_coe.1 hy)
  have := ha j
  have := hb j
  lia

/-- Contents supported on `1, …, m` agree iff they agree on the letters `1, …, m`. -/
theorem flaggedContent_eq_iff (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m)
    {T : ∀ j : Fin r, Sym ℕ (lam j - μ j)} (hT : T ∈ flaggedTableaux lam μ a b)
    {α : ℕ →₀ ℕ} (hα : ∀ k, k = 0 ∨ m < k → α k = 0) :
    flaggedContent T = α ↔ ∀ i : Fin m, flaggedContent T (i + 1) = α (i + 1) := by
  refine ⟨fun h i => by rw [h], fun h => Finsupp.ext fun k => ?_⟩
  by_cases hk : k = 0 ∨ m < k
  · rw [flaggedContent_eq_zero ha hb hT hk, hα k hk]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin m, k = i + 1 := ⟨⟨k - 1, by lia⟩, by simp only; lia⟩
    exact h i

/-- **Integral points of the flagged polytope.**  The number of integral points of
`P(λ/μ, α; a, b)` is the flagged skew Kostka number `K_{λ/μ,α}(a, b)` (`PROOF.md`, Section 1).
Letters are `1, …, m` with `1 ≤ a_j`, `b_j ≤ m`, and `α` is supported on `1, …, m`. -/
theorem card_polytope_int (hlam : Antitone lam) (hμ : Antitone μ) (hμlam : μ ≤ lam)
    (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) (α : ℕ →₀ ℕ)
    (hα : ∀ k, k = 0 ∨ m < k → α k = 0) :
    Nat.card (polytope (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ))
      (fun i : Fin m => (α (i + 1) : ℤ)) a b) = flaggedSkewKostka lam μ a b α := by
  set e := equivFlaggedTableaux hlam hμ hμlam ha hb
  have e1 : polytope (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ))
      (fun i : Fin m => (α (i + 1) : ℤ)) a b ≃
      {y : {x : Fin (m + 1) × Fin r → ℤ // IsPattern (fun j => (lam j : ℤ))
        (fun j => (μ j : ℤ)) x ∧
          InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) x} //
        content y.1 = fun i : Fin m => (α (i + 1) : ℤ)} :=
    (Equiv.subtypeEquivRight fun x => by rw [mem_polytope]; tauto).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun x => IsPattern (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) x ∧
          InBox (flagBox (fun j => (lam j : ℤ)) (fun j => (μ j : ℤ)) a b) x)
        (fun x => content x = fun i : Fin m => (α (i + 1) : ℤ))).symm
  have e2 := Equiv.subtypeEquiv (p := fun y => content y.1 = fun i : Fin m => (α (i + 1) : ℤ))
    (q := fun T => flaggedContent T.1 = α) e fun y => by
      rw [flaggedContent_eq_iff ha hb (e y).2 hα, funext_iff]
      refine forall_congr' fun i => ?_
      rw [content_eq_flaggedContent hlam hμ hμlam ha hb y i]
      exact Nat.cast_inj
  have e3 : {T : flaggedTableaux lam μ a b // flaggedContent T.1 = α} ≃
      {T // T ∈ (flaggedTableaux lam μ a b).filter fun T => flaggedContent T = α} :=
    { toFun := fun T => ⟨T.1.1, mem_filter.2 ⟨T.1.2, T.2⟩⟩
      invFun := fun T => ⟨⟨T.1, (mem_filter.1 T.2).1⟩, (mem_filter.1 T.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_finsetCard]
  rfl

end Equiv

end SkewGT
