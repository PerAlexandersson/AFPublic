/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import TauCeti.RingTheory.Morita.Progenerator
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBoundHereditary
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAbelianCategory
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBasicPresentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularFiniteModuleEquivalence
public import Mathlib.RingTheory.Morita.Basic

/-!
# The actual perpendicular category and finite modules over its acyclic path algebra

## Main declarations

* `PerpendicularBasicPresentation.pathMorita`: Morita equivalence to the actual path algebra.
* `PerpendicularBasicPresentation.perpendicularPathEquivalence`: the actual finite equivalence.
* `PerpendicularBasicPresentation.perpendicularPathEquivalence_linear`: base-field linearity.

Source: companion revision 6b849680, `models-proposition-1`, the perpendicular category.
TauCeti `RingTheory/Morita/Progenerator.lean`, d91980bd (Apache-2.0), restricts Morita equivalence
to finitely generated modules. All Morita and relation-free presentation premises are proved.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

include hT hQ

/-- The actual opposite generator end algebra is Morita equivalent to the actual path algebra. -/
theorem pathMorita : IsMoritaEquivalent k
    (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
    (pathAlgebra k P.Vertex) :=
  P.cornerMorita.trans k (.of_algEquiv k (P.pathAlgEquiv hT hQ).symm)

/-- Morita restriction supplies a base-field-linear equivalence on finite modules. -/
theorem exists_pathFiniteModuleEquivalence :
    ∃ F : FGModuleCat.{0} (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ ≌
      FGModuleCat.{0} (pathAlgebra k P.Vertex), F.functor.Linear k :=
  (exists_finiteModules_equivalence_iff_isMoritaEquivalent k _ _).mpr (P.pathMorita hT hQ)

/-- An actual k-linear equivalence of finite-module categories, through the actual full corner. -/
def pathFiniteModuleEquivalence :
    FGModuleCat.{0} (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ ≌
      FGModuleCat.{0} (pathAlgebra k P.Vertex) :=
  Classical.choose (exists_pathFiniteModuleEquivalence P hT hQ)

instance pathFiniteModuleEquivalence_linear :
    (P.pathFiniteModuleEquivalence hT hQ).functor.Linear k :=
  Classical.choose_spec (exists_pathFiniteModuleEquivalence P hT hQ)

/-- The actual coordinate perpendicular category is equivalent to finite path-algebra modules. -/
def perpendicularPathEquivalence :
    PerpendicularRepresentation E ≌ FGModuleCat.{0} (pathAlgebra k P.Vertex) :=
  (perpendicularFiniteModuleEquivalence E T hT).trans (P.pathFiniteModuleEquivalence hT hQ)

/-- This equivalence preserves the original base-field action on actual representation maps. -/
instance perpendicularPathEquivalence_linear :
    (P.perpendicularPathEquivalence hT hQ).functor.Linear k := by
  change ((perpendicularFiniteHomFunctor E T) ⋙
    (P.pathFiniteModuleEquivalence hT hQ).functor).Linear k
  infer_instance

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
