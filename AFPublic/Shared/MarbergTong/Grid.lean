module

public import AFPublic.Shared.MarbergTong.Ranks

/-!
# Rectangles and the first key column

Use zero-based indices, from the top and from the right. A cut is a length,
so an entry at position x belongs to the first t positions iff x < t.
For each t we follow the largest t labels as a single colour. The potential
in row_duality lets us pass one row from the pipe calculation to the key
calculation without introducing longest subsequences.
-/

@[expose] public section
namespace MarbergTong

abbrev Row := Nat → Bool
abbrev Diagram := Nat → Row

/-- Prefix counts after replacing the least member at least x by x,
or adjoining x when there is no such member (Shimozono–Yu, Def. 4.4). -/
def hit (x : Nat) (u : Counts) : Counts :=
  fun t => if x < t then max (u t) (u x + 1) else u t

/-- Scan a row in decreasing order of its column numbers. -/
def scan (b : Row) : Nat → Counts → Counts
  | 0, u => u
  | m + 1, u => scan b m (if b m then hit m u else u)

/-- First-column action of the reverse of the insertion word. -/
def sweep (D : Diagram) (m : Nat) : Nat → Nat → Counts → Counts
  | _, 0, u => u
  | p, k + 1, u => sweep D m (p + 1) k (scan (D p) m u)

def Increasing (u : Counts) : Prop := ∀ i j, i ≤ j → u i ≤ u j

variable {u : Counts} {b : Row} {n m t p s z : Nat}

theorem hit_inc (h : Increasing u) (x : Nat) : Increasing (hit x u) := by
  intro i j hij
  have := h i j hij
  unfold hit
  split <;> split <;> lia

theorem scan_inc (h : Increasing u) : Increasing (scan b m u) := by
  induction m generalizing u with
  | zero => exact h
  | succ m ih =>
    rw [scan]
    apply ih
    split
    · exact hit_inc h m
    · exact h

theorem scan_le :
    scan b m u t ≤ z ↔ u t ≤ z ∧ ∀ x, x < m → x < t → b x → u x + 1 ≤ z := by
  induction m generalizing u with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan, ih]
    have eq (x : Nat) (hx : x < m) :
        (if b m then hit m u else u) x = u x := by
      split <;> simp [hit, show ¬m < x by lia]
    constructor
    · rintro ⟨h, g⟩
      constructor
      · unfold hit at h
        by_cases bm : b m = true <;> by_cases mt : m < t <;> simp [bm, mt] at h <;> lia
      · intro x hx xt bx
        by_cases e : x = m
        · subst x
          simp [hit, bx, xt] at h
          lia
        · have lt : x < m := by lia
          rw [← eq x lt]
          exact g x lt xt bx
    · rintro ⟨h, g⟩
      constructor
      · by_cases bm : b m = true
        · by_cases mt : m < t
          · have := g m (by lia) mt bm
            simp [bm, hit, mt]
            lia
          · simp [bm, hit, mt, h]
        · simp [bm, h]
      · intro x hx xt bx
        rw [eq x hx]
        exact g x (by lia) xt bx

/-- If A is the count
strictly below and to the left, the lower input is green iff B = A,
and the left input is green iff C = A+1. A crossing takes the smaller
label to the right. -/
structure Tile (bump : Bool) (A B C E : Nat) : Prop where
  lower : A ≤ B ∧ B ≤ A + 1
  side : A ≤ C ∧ C ≤ A + 1
  route : E = B + if (if bump then B = A else B = A ∧ C = A+1) then 1 else 0

theorem Tile.rule {a d e f : Nat} {bump : Bool} (h : Tile bump a d e f) :
    f = if bump then a+1 else max d e := by
  obtain ⟨_, _, h⟩ := h
  cases bump <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    split at h <;> lia

/-- F p s counts green exits to the right in rows p,...,n-1,
restricted to columns s,...,t-1. Empty rectangles have zero count.
The left boundary receives no green and the bottom is entirely green. -/
structure Grid (D : Diagram) (n t : Nat) (F : Nat → Counts) : Prop where
  bottom : ∀ s, s ≤ t → F n s = 0
  side : ∀ p, p ≤ n → F p t = 0
  tile : ∀ p, p < n → ∀ s, s < t →
    Tile (D p s) (F (p+1) (s+1)) (F (p+1) s) (F p (s+1)) (F p s)

variable {D : Diagram} {F : Nat → Counts}

theorem row_duality (G : Grid D n t F) (hp : p < n) (ht : t ≤ m)
    (hu : Increasing u) :
    (∀ s, s ≤ t → u s + F p s ≤ z) ↔
      ∀ s, s ≤ t → scan (D p) m u s + F (p+1) s ≤ z := by
  constructor
  · intro h s hs
    have le (x : Nat) (hx : x ≤ t) : F (p+1) x ≤ F p x := by
      by_cases eq : x = t
      · subst x
        simp [G.side p (by lia), G.side (p+1) (by lia)]
      have := (G.tile p hp x (by lia)).route
      lia
    have := le s hs
    have := h s hs
    have hscan : scan (D p) m u s ≤ z - F (p+1) s := by
      apply scan_le.mpr
      refine ⟨by lia, ?_⟩
      intro x _ xs bx
      have down : F (p+1) s ≤ F (p+1) (x+1) := by
        suffices ∀ j, x+1 ≤ j → j ≤ t → F (p+1) j ≤ F (p+1) (x+1) from
          this s xs hs
        intro j
        induction j with
        | zero => intro a; lia
        | succ j ih =>
          intro a b
          by_cases eq : j = x
          · subst j; exact Nat.le_refl _
          have := (G.tile p hp j b).lower
          have := ih (by lia) (by lia)
          lia
      have hr := (G.tile p hp x (by lia)).rule
      rw [ite_eq_left bx] at hr
      have := h x (by lia)
      lia
    lia
  · intro h s hs
    have aux (x : Nat) (hx : x ≤ t) : u x + F (p+1) x ≤ z := by
      have := (scan_le.mp (Nat.le_refl (scan (D p) m u x))).1
      have := h x hx
      lia
    suffices ∀ l x, x+l = t → u x + F p x ≤ z from this (t-s) s (by lia)
    intro l
    induction l with
    | zero =>
      intro x hx
      simp only [Nat.add_zero] at hx
      subst x
      have := aux t (by lia)
      rw [G.side _ (by lia)]
      lia
    | succ l ih =>
      intro x hx
      rw [(G.tile p hp x (by lia)).rule]
      split
      · next bx =>
        have := (scan_le.mp (Nat.le_refl (scan (D p) m u (x+1)))).2 x
          (by lia) (by lia) bx
        have := h (x+1) (by lia)
        lia
      · have := aux x (by lia)
        have := ih (x+1) (by lia)
        have := hu x (x+1) (by lia)
        lia

theorem exits (G : Grid D n t F) (hp : p ≤ n) (ht : t ≤ m) :
    F p 0 = sweep D m p (n-p) (fun _ => 0) t := by
  have aux (k p : Nat) (a : Counts) (ha : Increasing a) (hk : p+k = n) (z : Nat) :
      (∀ s, s ≤ t → a s + F p s ≤ z) ↔ sweep D m p k a t ≤ z := by
    induction k generalizing p a with
    | zero =>
      simp only [Nat.add_zero] at hk
      subst p
      rw [sweep]
      constructor
      · intro h
        have := h t (by lia)
        lia
      · intro h s hs
        rw [G.bottom s hs]
        exact Nat.le_trans (ha s t hs) h
    | succ k ih =>
      rw [sweep, row_duality G (by lia) ht ha]
      exact ih _ _ (scan_inc ha) (by lia)
  have hz := aux (n-p) p (fun _ => 0) (by intro i j _; exact Nat.le_refl _) (by lia)
  apply Nat.le_antisymm
  · simpa using (hz _).mpr (Nat.le_refl _) 0 (Nat.zero_le _)
  · apply (hz _).mp
    intro s hs
    simp only [Nat.zero_add]
    induction s with
    | zero => exact Nat.le_refl _
    | succ s ih =>
      by_cases e : p = n
      · subst p
        rw [G.bottom _ hs, G.bottom _ (by lia)]
        exact Nat.le_refl _
      have h := G.tile p (by lia) s hs
      have := h.side
      have := ih (by lia)
      have hq := h.rule
      split at hq <;> lia
end MarbergTong
