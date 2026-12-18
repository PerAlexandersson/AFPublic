/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveModules
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEpimorphisms
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor
import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Categorical projectives have actual coordinate Ext vanishing

## Main declarations

* `ext_subsingleton_of_retract`: coordinate Ext vanishing passes to actual retracts.
* `relative_projective_of_projective`: categorical projectivity implies coordinate projectivity.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular category.
We split an already constructed actual projective cover and use actual extension pullbacks.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {a b c : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b) (C : CoordRep k Q c)

/-- Actual coordinate Ext vanishing passes from a representation to any of its retracts. -/
theorem ext_subsingleton_of_retract (i : homSpace A B) (p : homSpace B A)
    (hpi : homComp p i = homSpaceId A) (hB : Subsingleton (extSpace B C)) :
    Subsingleton (extSpace A C) := by
  have hleft : Function.LeftInverse (extPullback i C) (extPullback p C) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      change extPullback i C (extPullback p C
        ((LinearMap.range (homDifferential A C)).mkQ z)) = _
      rw [extPullback_mk, extPullback_mk]
      apply congrArg (LinearMap.range (homDifferential A C)).mkQ
      funext u v r
      apply LinearMap.ext
      intro y
      exact congrArg (z u v r) (congrArg (fun f ↦ f.val u y) hpi)
  let := hB
  exact hleft.injective.subsingleton

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- A categorical projective is a retract of an actual relative-projective cover, so its
coordinate Ext vanishes against every actual perpendicular target. -/
theorem relative_projective_of_projective
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (A B : PerpendicularRepresentation E) [Projective A] :
    Subsingleton (extSpace A.representation B.representation) := by
  obtain ⟨P⟩ := exists_perpendicular_projective_cover E T hT hQ
    A.representation A.hom_zero A.ext_zero
  let p : P.object.asObject ⟶ A := P.projection
  let : Epi p := (perpendicular_epi_iff_vertex_surjective E p).mpr P.surjective
  let i : A ⟶ P.object.asObject := Projective.factorThru (𝟙 A) p
  have hpi : homComp p i = homSpaceId A.representation :=
    Projective.factorThru_comp (𝟙 A) p
  exact ext_subsingleton_of_retract A.representation P.object.representation B.representation
    i p hpi (P.object.relative_projective B.dimension B.representation B.hom_zero B.ext_zero)

end Quiver.RepSpace.Reduction
