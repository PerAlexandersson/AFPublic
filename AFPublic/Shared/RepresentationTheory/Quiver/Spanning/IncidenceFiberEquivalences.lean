/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexCauchyCharacters
import Mathlib.Tactic

/-! # The actual GL representation on a single incidence fibre -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open TauCeti

variable {Q : Type} [Quiver Q] (a : Q → ℕ) (d : ArrowIndex Q → ℕ)
variable (p : ∀ e : ArrowIndex Q, (d e).Partition)

/-- The head incidence, transported to its actual vertex group, is the dual Weyl module. -/
def headIncidenceFiberEquiv (q : Q) (e : ArrowIndex Q) (he : e.2.1 = q) :
    Representation.Equiv
      ((arrowIncidenceRep a d p (.inl e)).comp
        (vertexFiberGaugeHom (G := fun v ↦ Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
          arrowIncidenceVertex q ⟨.inl e, he⟩))
      (weylRepOfShape ℂ (a q) (YoungDiagram.ofPartition (p e))).dual := by
  subst q
  refine .mk (LinearEquiv.refl ℂ _) (fun g ↦ ?_)
  ext x
  rfl

/-- The tail incidence, transported to its actual vertex group, is the Weyl module. -/
def tailIncidenceFiberEquiv (q : Q) (e : ArrowIndex Q) (he : e.1 = q) :
    Representation.Equiv
      ((arrowIncidenceRep a d p (.inr e)).comp
        (vertexFiberGaugeHom (G := fun v ↦ Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
          arrowIncidenceVertex q ⟨.inr e, he⟩))
      (weylRepOfShape ℂ (a q) (YoungDiagram.ofPartition (p e))) := by
  subst q
  refine .mk (LinearEquiv.refl ℂ _) (fun g ↦ ?_)
  ext x
  rfl

end Quiver.RepSpace.Spanning
