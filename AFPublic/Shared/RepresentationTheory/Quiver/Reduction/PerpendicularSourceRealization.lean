/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSubobjectLift
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ArrowPathCoordinateIsomorphisms
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceExtension
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathModuleCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport

/-!
# Actual new realizations of universal source extensions

## Main declarations

* `PerpendicularBasicPresentation.coordinateTransport`: the actual new coordinate representation.
* `PerpendicularBasicPresentation.coordinateTransport_subrep_lift`: every actual new subobject
  lifts inside the prescribed old object, rather than a different numerical realization.
* `PerpendicularBasicPresentation.exists_universalSource_transport`: the actual universal
  extension, its new representation, exact dimension, and all subobject dimensions.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
The remaining stable composition flag is separate from this constructed representation transport.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Choose actual coordinates on the image of the prescribed old perpendicular object. -/
def coordinateTransport (B : PerpendicularRepresentation E) :
    CoordRep k P.Vertex (P.transportDimension hT hQ B) := by
  let : FiniteDimensional k (pathAlgebra k P.Vertex) :=
    finiteDimensional_pathAlgebra_of_isAcyclic k P.Vertex (P.isAcyclic hT hQ)
  exact pathModuleCoordinateRep ((P.perpendicularPathEquivalence hT hQ).functor.obj B)

/-- All new subobjects lift inside this same prescribed old perpendicular object. -/
theorem coordinateTransport_subrep_lift (B : PerpendicularRepresentation E) :
    ∀ d, HasSubrepOfDim (P.coordinateTransport hT hQ B) d →
      HasSubrepOfDim B.representation (P.simpleDimensionMap hT hQ d) := by
  let : FiniteDimensional k (pathAlgebra k P.Vertex) :=
    finiteDimensional_pathAlgebra_of_isAcyclic k P.Vertex (P.isAcyclic hT hQ)
  exact P.subrep_dimension_lift hT hQ (P.coordinateTransport hT hQ B) B
    (arrowPathModuleCoordinateIso ((P.perpendicularPathEquivalence hT hQ).functor.obj B))

/-- Construct the general universal extension and its actual new realization, with exact lifting. -/
theorem exists_universalSource_transport {a : Q → ℕ} (U : CoordRep k Q a)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hHom : Subsingleton (homSpace E U))
    (hExt : Subsingleton (extSpace E E)) :
    ∃ (V : UniversalSourceExtension E U) (a' : P.Vertex → ℕ)
      (A' : CoordRep k P.Vertex a'),
      P.simpleDimensionMap hT hQ a' = a + Module.finrank k (extSpace E U) • e ∧
        ∀ d, HasSubrepOfDim A' d → HasSubrepOfDim V.total (P.simpleDimensionMap hT hQ d) := by
  classical
  let V := Classical.choice (universalSourceExtension_nonempty E U hEnd hHom)
  let B : PerpendicularRepresentation E := {
    dimension := V.dimension
    representation := V.total
    hom_zero := (V.perpendicular hHom hExt).1
    ext_zero := (V.perpendicular hHom hExt).2 }
  refine ⟨V, P.transportDimension hT hQ B, P.coordinateTransport hT hQ B, ?_, ?_⟩
  · have h := P.simpleDimensionMap_transportDimension hT hQ B
    change P.simpleDimensionMap hT hQ (P.transportDimension hT hQ B) = V.dimension at h
    rw [V.dimension_eq, V.multiplicity_eq] at h
    exact h
  · exact P.coordinateTransport_subrep_lift hT hQ B

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
