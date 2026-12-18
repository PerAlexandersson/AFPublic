/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TwoCharacterModel

/-!
# Character nonvanishing and the exact remaining stability inputs

## Main declarations

* `CharacterNonvanishing`: nonvanishing of an actual complete positive ray section.
* `semistable_and_balanced_of_characterNonvanishing`: the proved direction of King,
  including cancellation of the positive degree.
* `CharacterKingNonvanishingInput`: only the converse of King, with balance explicit.
* `FinalPresentingCharacterRecoveryInput`: the precise character-recovery consequence
  needed after codimension-two termination, separated from quotient and rigidity data.

Paper lemmas: DW Theorem 2.41 (King's criterion); companion `models-proposition-1`,
final ample-character paragraph and equation `models-eq-sections`.
The converse and recovery propositions are definitions, not assumptions or proved witnesses.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (b : Q → ℕ) (χ : Q → ℤ)

/-- An actual positive-degree semi-invariant nonzero at the representation. -/
def CharacterNonvanishing (B : CoordRep k Q b) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f ∈ semiInvariants k b (n • χ),
    MvPolynomial.eval (arrowCoords b b k B) f ≠ 0

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Character scaling multiplies every numerical weight by the same positive degree. -/
theorem weight_character_nsmul (n : ℕ) (d : Q → ℕ) :
    weight (n • χ) d = (n : ℤ) * weight χ d := by
  simp [weight, Finset.mul_sum, mul_assoc]

/-- The nonvanishing direction requires no geometric quotient or finite-generation input. -/
theorem semistable_and_balanced_of_characterNonvanishing [Infinite k] (B : CoordRep k Q b)
    (hB : CharacterNonvanishing b χ B) : IsSemistable χ B ∧ weight χ b = 0 := by
  obtain ⟨n, hn, f, hf, hv⟩ := hB
  have hn' : 0 < (n : ℤ) := Nat.cast_pos.mpr hn
  constructor
  · intro K
    have h := (isSemistable_of_eval_ne_zero hf B hv) K
    rw [weight_character_nsmul] at h
    by_contra! hpos
    exact (not_lt_of_ge h) (mul_pos hn' hpos)
  · have h := weight_eq_zero_of_eval_ne_zero hf B hv
    rw [weight_character_nsmul] at h
    exact (mul_eq_zero.mp h).resolve_left hn'.ne'

/-- Only the nonvanishing converse of King remains here; total balance is indispensable.
Paper lemma: DW Theorem 2.41, King's numerical criterion. -/
def CharacterKingNonvanishingInput : Prop :=
  weight χ b = 0 → ∀ B : CoordRep k Q b, IsSemistable χ B → CharacterNonvanishing b χ B

/-- The complete King equivalence follows from precisely the named converse. -/
theorem characterNonvanishing_iff [Infinite k]
    (hKing : CharacterKingNonvanishingInput (k := k) b χ) (hb : weight χ b = 0)
    (B : CoordRep k Q b) : CharacterNonvanishing b χ B ↔ IsSemistable χ B :=
  ⟨fun h ↦ (semistable_and_balanced_of_characterNonvanishing b χ B h).1, hKing hb B⟩

/-- The exact final character conclusion for the specified transported open. Its proof
uses an actual ample line, torsor descent, and Hartogs extension across codimension two.
Paper lemma: `models-proposition-1`, final ample-character paragraph. Quotient, universal
family, rigidity and codimension are deliberately separate obligations. -/
def FinalPresentingCharacterRecoveryInput (O : Set (CoordRep k Q b)) : Prop :=
  ∃ χ : Q → ℤ, weight χ b = 0 ∧
    (∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0) ∧
    (∀ B, B ∈ O ↔ IsDimensionStable χ B) ∧
    (∀ B, B ∈ O ↔ IsSemistable χ B)

end Quiver.RepSpace.Reduction
