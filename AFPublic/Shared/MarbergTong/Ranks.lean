module

/-!
Column bounds and prefix comparisons. Column indices start at zero and the keys
are padded with empty columns. The inputs to Growth are the consequences
of the Shimozono--Yu column updates at a pair of fixed thresholds.
-/
@[expose] public section
namespace MarbergTong

abbrev Counts := Nat → Nat
def Bound (r l : Counts) (z : Nat) : Prop := ∀ j, r j ≤ l j + z

structure Growth (r l a b : Counts) (c : Nat) : Prop where
  elsewhere : ∀ j, j ≠ c → a j = r j ∧ b j = l j
  right : r c ≤ a c ∧ a c ≤ r c + 1
  left : l c ≤ b c ∧ b c ≤ l c + 1
  nestedR : ∀ j, a (j + 1) ≤ a j
  nestedL : ∀ j, l (j + 1) ≤ l j
  missedL : b c = l c → ∃ j, c = j + 1 ∧ l j = l c
  missedR : a c = r c → a (c + 1) = a c

variable {r l a b : Counts} {c z : Nat}

theorem growth_iff (s : Growth r l a b c) : Bound a b z ↔ Bound r l z := by
  constructor
  · intro h j
    by_cases hj : j = c
    · subst j
      have := h c
      have := s.left
      by_cases hr : a c = r c
      · have := s.missedR hr
        have := h (c + 1)
        have := s.nestedL c
        have := s.elsewhere (c + 1) (by lia)
        lia
      · have := s.right
        lia
    · have := s.elsewhere j hj
      have := h j
      lia
  · intro h j
    by_cases hj : j = c
    · subst j
      have := h c
      have := s.right
      by_cases hl : b c = l c
      · obtain ⟨i, hi, he⟩ := s.missedL hl
        have := h i
        have := s.nestedR i
        have := s.elsewhere i (by lia)
        subst c
        lia
      · have := s.left
        lia
    · have := s.elsewhere j hj
      have := h j
      lia

-- One key column, as a function of its prefix length.
def Transfer (r q : Counts) (kMax : Nat) (v : Nat) : Prop :=
  ∀ z, (∀ k, k ≤ kMax → r k + q k ≤ k + z) ↔ v ≤ z

theorem identity_cut (n p : Nat) (hp : p ≤ n)
    (mono : ∀ k, k ≤ p → r k ≤ r p) (slope : ∀ k, p ≤ k → r k + p ≤ k + r p) :
    Transfer r (fun k => min k p) n (r p) := by
  intro z
  constructor
  · intro h
    have := h p hp
    lia
  · intro hz k _
    by_cases hk : k ≤ p
    · have := mono k hk
      lia
    · have := slope k (by lia)
      lia

theorem swap_cut {n x y : Nat} {u v : Counts}
    (hu : Transfer r u n x) (hv : Transfer r v n y) :
    Transfer r (fun k => max (u k) (v k - 1)) n (max x (y - 1)) := by
  intro z
  have h := hu z
  have g := hv (z + 1)
  constructor
  · intro h'
    have h₁ : x ≤ z := h.mp (by
      intro k hk
      have := h' k hk
      lia)
    have h₂ : y ≤ z + 1 := g.mp (by
      intro k hk
      have := h' k hk
      lia)
    lia
  · intro hz k hk
    have := h.mpr (by lia) k hk
    have := g.mpr (by lia) k hk
    lia

end MarbergTong
