/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomInjectivity
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor
import Mathlib.Tactic

/-!
# Perpendicular monomorphisms are actual vertexwise injections

## Main declarations

* `PerpendicularRepresentation.vertex_injective_of_mono`: categorical subobjects lift to
  actual old vertex subspaces, tested using the actual universal-projective objects.

Source: companion revision 6b849680, `models-proposition-1`, subobject-transport paragraph.
No scheme-valued family or geometric exactness provider is required for this pointwise fact.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- A mono in the concrete perpendicular category is injective at every old vertex. -/
theorem PerpendicularRepresentation.vertex_injective_of_mono
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total))
    {A B : PerpendicularRepresentation E} (f : A ⟶ B) [Mono f] :
    ∀ v, Function.Injective (f.val v) := by
  classical
  apply vertex_injective_of_homModuleMap_injective E T A.representation B.representation
    A.hom_zero A.ext_zero B.hom_zero B.ext_zero f
  intro g h hgh
  apply (homSpacePiSourceEquiv (fun v ↦ (T v).total) A.representation).injective
  funext v
  let C : PerpendicularRepresentation E := {
    dimension := (T v).q
    representation := (T v).total
    hom_zero := (hT v).1
    ext_zero := (hT v).2 }
  let g' : C ⟶ A := homSpacePiSourceEquiv (fun v ↦ (T v).total) A.representation g v
  let h' : C ⟶ A := homSpacePiSourceEquiv (fun v ↦ (T v).total) A.representation h v
  have he : g' ≫ f = h' ≫ f := by
    have hc := congrArg (fun z ↦
      homSpacePiSourceEquiv (fun v ↦ (T v).total) B.representation z v) hgh
    exact hc
  exact (cancel_mono f).mp he

end Quiver.RepSpace.Reduction
