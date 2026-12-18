/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RelationFreeQuiverHeight
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HereditaryBoundRelations
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBoundHereditary
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBasicPresentation

/-!
# The actual perpendicular basic corner is an acyclic path algebra

## Main declarations

* `PerpendicularBasicPresentation.ker_eq_bot`: its actual relation ideal vanishes.
* `PerpendicularBasicPresentation.pathAlgEquiv`: the original presentation is an algebra iso.
* `PerpendicularBasicPresentation.acyclicBy`: an actual strictly increasing height.

Source: companion revision 6b849680, `models-proposition-1`, the hereditary perpendicular
category paragraph. No relation-elimination, acyclicity or Morita provider is assumed.
The integral dimension lattice and the enumerative comparison are subsequent obligations.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open TauCeti

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

include hT hQ

/-- The actual admissible relation ideal of the selected basic corner is zero. -/
theorem ker_eq_bot : RingHom.ker P.presentation.toRingHom = ⊥ :=
  admissibleIdeal_eq_bot_of_globalDimension_le_one _ P.admissible
    (P.quotient_globalDimension_le_one hT hQ)

/-- The displayed presentation itself, without changing its vertices or arrows, is an iso. -/
def pathAlgEquiv : pathAlgebra k P.Vertex ≃ₐ[k] P.idem.Corner :=
  AlgEquiv.ofBijective P.presentation
    ⟨(RingHom.injective_iff_ker_eq_bot P.presentation.toRingHom).mpr (P.ker_eq_bot hT hQ),
      P.surjective⟩

/-- The actual presented quiver has no oriented cycles. -/
theorem isAcyclic : TauCeti.Quiver.IsAcyclic P.Vertex :=
  isAcyclic_of_admissibleIdeal_eq_bot _ P.admissible (P.ker_eq_bot hT hQ)

/-- A concrete natural-number height on the actual presented vertices. -/
theorem acyclicBy : IsAcyclicBy (pathCountHeight P.Vertex) :=
  pathCountHeight_acyclic (P.isAcyclic hT hQ)

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
