/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularFiniteModuleEquivalence
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic

/-!
# Linearity and the actual abelian structure of the perpendicular category

## Main declarations

* `perpendicularFiniteHomFunctor_linear`: the constructed equivalence respects the base field.
* `perpendicularRepresentationAbelian`: the actual coordinate category is abelian.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular-category
paragraph. The abelian structure is transported from the proved module equivalence; it is
not an input to essential surjectivity and is not inferred from equal Euler numbers.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The categorical base-field action is the original action on representation maps. -/
instance perpendicularFiniteHomFunctor_linear : (perpendicularFiniteHomFunctor E T).Linear k where
  map_smul {A B} f c := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    change c • f.val i (h.val i x) = f.val i (h.val i (c • x))
    rw [map_smul, map_smul]

/-- An abelian structure on the concrete coordinate perpendicular category, supplied by
its actual finite-module equivalence. No noetherian or abelian provider is assumed. -/
@[instance_reducible]
def perpendicularRepresentationAbelian
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) : Abelian (PerpendicularRepresentation E) := by
  let Γ := (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
  let _ : IsNoetherianRing Γ := IsNoetherianRing.of_finite k Γ
  let F := perpendicularFiniteHomFunctor E T
  let _ : F.Full := perpendicularFiniteHomFunctor_full E T hT
  let _ : F.EssSurj := perpendicularFiniteHomFunctor_essSurj E T hT
  let _ : F.IsEquivalence := {}
  let _ : HasFiniteProducts (PerpendicularRepresentation E) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence F⟩
  exact abelianOfEquivalence F

end Quiver.RepSpace.Reduction
