/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBasicPresentation
import Mathlib.Tactic
import TauCeti.RingTheory.Morita.GlobalDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHereditaryAlgebra
public import Mathlib.RingTheory.Morita.Basic
import TauCeti.RingTheory.Morita.Corner
public import TauCeti.RingTheory.GlobalDimension

/-!
# The actual bound-quiver quotient is hereditary

## Main declarations

* `PerpendicularBasicPresentation.cornerMorita`: Morita equivalence through its actual idempotent.
* `PerpendicularBasicPresentation.quotientAlgEquiv`: the actual quotient is its basic corner.
* `PerpendicularBasicPresentation.quotient_globalDimension_le_one`: heredity transferred to it.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-category paragraph.
TauCeti `RingTheory/Morita/GlobalDimension.lean`, d91980bd (Apache-2.0), supplies Morita
invariance of global dimension. The remaining ideal-triviality argument is algebraic;
no provider is introduced for it and no acyclic quiver is asserted prematurely.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open TauCeti

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)

omit [Finite Q] in
/-- The selected full corner is Morita equivalent to the actual opposite end algebra. -/
theorem cornerMorita : IsMoritaEquivalent k
    (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ P.idem.Corner :=
  P.idem.isMoritaEquivalent_corner k P.full

/-- The defining ideal is exactly the actual kernel of the displayed surjection. -/
def quotientAlgEquiv : (pathAlgebra k P.Vertex ⧸ RingHom.ker P.presentation.toRingHom) ≃ₐ[k]
    P.idem.Corner :=
  Ideal.quotientKerAlgEquivOfSurjective P.surjective

/-- Heredity holds for the actual bound-quiver quotient, with its relation ideal retained. -/
theorem quotient_globalDimension_le_one [∀ i j : Q, Finite (i ⟶ j)]
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    TauCeti.globalDimension.{0}
      (pathAlgebra k P.Vertex ⧸ RingHom.ker P.presentation.toRingHom) ≤ 1 := by
  rw [P.quotientAlgEquiv.toRingEquiv.globalDimension_eq]
  rw [← P.cornerMorita.globalDimension_eq]
  exact perpendicularEnd_globalDimension_le_one E T hT hQ

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
