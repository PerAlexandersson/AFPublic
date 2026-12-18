/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSemisimpleDegreeZero
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PairBlockCoordinates
import Mathlib.Tactic

/-! # Constant coordinates on the complementary differential images -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Matrix indices of the actual complementary image spaces, retaining their block labels. -/
abbrev ComplementIndex (x y : P.Vertex → ℕ) :=
  PairBlockIndex (k := k) (fun (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) ↦
    LinearMap.range (P.simpleDifferential hT hQ p.1 q.1))

/-- A fixed basis for each simple-pair image, with no mixing between different block weights. -/
def complementCoordinates (x y : P.Vertex → ℕ) :
    P.semisimpleComplement hT hQ x y ≃ₗ[k] (P.ComplementIndex hT hQ x y → k) :=
  pairBlockCoordinates (fun (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) ↦
    LinearMap.range (P.simpleDifferential hT hQ p.1 q.1))

/-- Zero in a particular actual image block gives zero in all its basis coordinates. -/
theorem complementCoordinates_zero_block (x y : P.Vertex → ℕ)
    (z : P.semisimpleComplement hT hQ x y) (p : FiniteExtFamily.Copy x)
    (q : FiniteExtFamily.Copy y) (hz : z p q = 0)
    (t : Fin (Module.finrank k (LinearMap.range (P.simpleDifferential hT hQ p.1 q.1)))) :
    P.complementCoordinates hT hQ x y z ⟨p, q, t⟩ = 0 :=
  pairBlockCoordinates_zero_block
    (fun (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) ↦
      LinearMap.range (P.simpleDifferential hT hQ p.1 q.1)) z p q hz t

set_option maxHeartbeats 1000000 in
-- Instantiate the generic support lemma in the dependent actual simple-pair image spaces.
/-- A coordinate vector in one copy pair has zero components in every other pair. -/
theorem complementCoordinates_single_off_block (x y : P.Vertex → ℕ)
    [DecidableEq (P.ComplementIndex hT hQ x y)]
    (j : P.ComplementIndex hT hQ x y) (p : FiniteExtFamily.Copy x)
    (q : FiniteExtFamily.Copy y) (hpq : p ≠ j.1 ∨ q ≠ j.2.1) :
    (P.complementCoordinates hT hQ x y).symm (Pi.single j 1) p q = 0 :=
  pairBlockCoordinates_single_off_block
    (fun (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) ↦
      LinearMap.range (P.simpleDifferential hT hQ p.1 q.1)) j p q hpq

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
