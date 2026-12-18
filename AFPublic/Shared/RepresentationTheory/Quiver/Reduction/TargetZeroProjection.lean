/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupport
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex

/-! # The zero-target projection and its remaining invariant-theory inputs -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The left Euler weight `⟨a,-⟩`, with the inverse-pullback convention of `semiInvariants`. -/
def coordLeftEulerWeight (a : Q → ℕ) (j : Q) : ℤ :=
  (a j : ℤ) - ∑ i, (Fintype.card (i ⟶ j) : ℤ) * a i

/-- The coordinate left weight is exactly the Euler pairing against a vertex simple. -/
theorem coordLeftEulerWeight_eq_eulerForm [DecidableEq Q] (a : Q → ℕ) (j : Q) :
    coordLeftEulerWeight a j = eulerForm Q (fun i ↦ (a i : ℤ)) (Pi.single j 1) := by
  classical
  simp [coordLeftEulerWeight, eulerForm, Pi.single_apply]

/-- The complete target-space form of DW reciprocity, beyond row/column rank reciprocity.
This proposition is an input, not a theorem or an installed instance. -/
def CircleReciprocityInput (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ a b : Q → ℕ, circ k a b = Module.finrank k (semiInvariants k b (coordLeftEulerWeight a))

/-- Supported target-side weight realization from determinantal spanning.
Only weights on the actual support are prescribed; no sincerity is silently assumed. -/
def LeftWeightEffectivityInput (k : Type u) [Field k] (b : Q → ℕ) : Prop :=
  ∀ θ : Q → ℤ, semiInvariants k b θ ≠ ⊥ →
    ∃ a : Q → ℕ, ∀ i, b i ≠ 0 → coordLeftEulerWeight a i = θ i

variable [DecidableEq Q] {a b : Q → ℕ} (v : Q) (hb : b v = 0)

include hb in
/-- The left-weight comparison suffices for coefficient preservation under target deletion.
The circle-to-target-space identification remains the explicitly named reciprocity input. -/
theorem circ_deleteVertex_of_left_weight [Infinite k]
    (hR : CircleReciprocityInput k Q) (hR' : CircleReciprocityInput k (DeletedVertex v))
    (a' : DeletedVertex v → ℕ)
    (hw : ∀ i : DeletedVertex v, b i.val ≠ 0 →
      coordLeftEulerWeight a' i = coordLeftEulerWeight a i.val) :
    circ k a' (fun i : DeletedVertex v ↦ b i.val) = circ k a b := by
  rw [hR' a' _, hR a b]
  rw [semiInvariants_eq_of_weight_eq_on_support _ _ _ hw]
  exact (deleteSemiInvariantsEquiv (k := k) v hb (coordLeftEulerWeight a)).finrank_eq

include hb in
/-- A positive pair with zero target support has a coefficient-preserving projected source,
conditional precisely on target reciprocity and supported left-weight effectivity. -/
theorem exists_circ_deleteVertex_of_zero_target [Infinite k]
    (hR : CircleReciprocityInput k Q) (hR' : CircleReciprocityInput k (DeletedVertex v))
    (hE : LeftWeightEffectivityInput k (fun i : DeletedVertex v ↦ b i.val))
    (hpos : 0 < circ k a b) :
    ∃ a' : DeletedVertex v → ℕ,
      (∀ i : DeletedVertex v, b i.val ≠ 0 →
        coordLeftEulerWeight a' i = coordLeftEulerWeight a i.val) ∧
      circ k a' (fun i : DeletedVertex v ↦ b i.val) = circ k a b := by
  let θ : DeletedVertex v → ℤ := fun i ↦ coordLeftEulerWeight a i.val
  have hθ : semiInvariants k (fun i : DeletedVertex v ↦ b i.val) θ ≠ ⊥ := by
    intro hbot
    have he := (deleteSemiInvariantsEquiv (k := k) v hb (coordLeftEulerWeight a)).finrank_eq
    change Module.finrank k (semiInvariants k (fun i : DeletedVertex v ↦ b i.val) θ) =
      Module.finrank k (semiInvariants k b (coordLeftEulerWeight a)) at he
    rw [hbot, finrank_bot, ← hR a b] at he
    lia
  obtain ⟨a', ha'⟩ := hE θ hθ
  exact ⟨a', ha', circ_deleteVertex_of_left_weight v hb hR hR' a' ha'⟩

end Quiver.RepSpace.Reduction
