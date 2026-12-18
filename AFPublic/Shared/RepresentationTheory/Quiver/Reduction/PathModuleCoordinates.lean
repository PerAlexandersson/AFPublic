/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ArrowRepresentationComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathProjectiveHomDimensions
import TauCeti.CategoryTheory.Linear.FullyFaithful
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveResolution
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

/-!
# Actual finite coordinates on path-algebra modules

## Main declarations

* `pathModuleCoordinates`: actual coordinates on the vertex components.
* `pathModuleCoordinateRep`: the actual coordinate representation of its dimension vector.
* `pathModuleCoordinateHomEquiv`: the actual linear Hom comparison.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular category.
TauCeti `RepresentationTheory/Quiver/Representation/OfModule.lean`, d91980bd (Apache-2.0),
provides the module-to-path-functor comparison; all arrow-coordinate changes are constructed here.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [FiniteDimensional k (pathAlgebra k Q)]

/-- Finite path modules have finite-dimensional actual vertex components. -/
instance finiteDimensional_pathModule_vertex (M : FGModuleCat.{0} (pathAlgebra k Q)) (v : Q) :
    FiniteDimensional k (((quiverRepFunctor k Q).obj M.obj).obj v) := by
  let : FiniteDimensional k M.obj := Module.Finite.trans (pathAlgebra k Q) M.obj
  exact (isFinDim_iff.mp (isFinDim_quiverRepFunctor_obj k Q M.obj inferInstance)) v

/-- Actual coordinates with the dimension prescribed by the path-module dimension vector. -/
def pathModuleCoordinates (M : FGModuleCat.{0} (pathAlgebra k Q)) (v : Q) :
    (((quiverRepFunctor k Q).obj M.obj).obj v) ≃ₗ[k] (Fin (pathModuleDimension M v) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact (dimVector_apply _ _).symm)

/-- The actual coordinate representation, retaining its actual vertex coordinate changes. -/
def pathModuleCoordinateRep (M : FGModuleCat.{0} (pathAlgebra k Q)) :
    CoordRep k Q (pathModuleDimension M) :=
  transport (pathModuleCoordinates M) (arrowRepresentation ((quiverRepFunctor k Q).obj M.obj))

/-- The complete actual Hom comparison, including the original base-field action. -/
def pathModuleCoordinateHomEquiv (M N : FGModuleCat.{0} (pathAlgebra k Q)) :
    (M ⟶ N) ≃ₗ[k] homSpace (pathModuleCoordinateRep M) (pathModuleCoordinateRep N) :=
  (((finitePathHomEquiv M N).trans
    ((quiverRepFunctor k Q).homLinearEquiv k M.obj N.obj)).trans
    (quiverArrowHomEquiv ((quiverRepFunctor k Q).obj M.obj)
      ((quiverRepFunctor k Q).obj N.obj)).symm).trans
    (homSpaceTransport (pathModuleCoordinates M) (pathModuleCoordinates N)
      (arrowRepresentation ((quiverRepFunctor k Q).obj M.obj))
      (arrowRepresentation ((quiverRepFunctor k Q).obj N.obj)))

end Quiver.RepSpace.Reduction
