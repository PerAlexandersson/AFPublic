/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularMonomorphisms
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteArrowModules
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions

/-!
# Actual subobject-dimension lifting under the perpendicular equivalence

## Main declarations

* `PerpendicularBasicPresentation.inverseModule_dimension`: exact dimensions of an inverse image.
* `PerpendicularBasicPresentation.subrep_dimension_lift`: actual image subspaces lift every
  subrepresentation, with its exact simple-dimension map.
* `PerpendicularBasicPresentation.exists_preimage_with_subrep_lift`: an actual perpendicular
  old realization with lifting, for every new representation.

Source: companion revision 6b849680, `models-proposition-1`, subobject-transport paragraph.
This is pointwise algebra; it asserts no arbitrary-base family equivalence or frame torsor.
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

/-- The inverse image has exactly the positive simple-dimension vector. -/
theorem inverseModule_dimension (M : FGModuleCat.{0} (pathAlgebra k P.Vertex)) :
    ((P.perpendicularPathEquivalence hT hQ).inverse.obj M).dimension =
      P.simpleDimensionMap hT hQ (pathModuleDimension M) := by
  let F := P.perpendicularPathEquivalence hT hQ
  have hd : P.transportDimension hT hQ (F.inverse.obj M) = pathModuleDimension M := by
    exact dimVector_eq_of_iso ((quiverRepFunctor k P.Vertex).mapIso
      ((forget₂ (FGModuleCat.{0} (pathAlgebra k P.Vertex))
        (ModuleCat.{0} (pathAlgebra k P.Vertex))).mapIso (F.counitIso.app M)))
  rw [← P.simpleDimensionMap_transportDimension hT hQ (F.inverse.obj M), hd]

/-- Every new subrepresentation lifts to actual old image subspaces of the right dimension. -/
theorem subrep_dimension_lift {a' : P.Vertex → ℕ} (A' : CoordRep k P.Vertex a')
    (B : PerpendicularRepresentation E)
    (η : arrowPathModule A' ≅ (P.perpendicularPathEquivalence hT hQ).functor.obj B) :
    ∀ d, HasSubrepOfDim A' d →
      HasSubrepOfDim B.representation (P.simpleDimensionMap hT hQ d) := by
  classical
  let F := P.perpendicularPathEquivalence hT hQ
  intro d hd
  obtain ⟨K, hK⟩ := hd
  let M := arrowPathModule K.restrict
  let C := F.inverse.obj M
  let m := arrowPathModuleMap K.inclusion
  let _ : Mono m := arrowPathModuleMap_mono K.inclusion
    (fun v ↦ (K.carrier v).subtype_injective)
  let f : C ⟶ B := F.inverse.map (m ≫ η.hom) ≫ (F.unitIso.app B).inv
  let _ : Mono f := by dsimp [f]; infer_instance
  have hf := PerpendicularRepresentation.vertex_injective_of_mono E T hT f
  have hC : C.dimension = P.simpleDimensionMap hT hQ d := by
    have hc := P.inverseModule_dimension hT hQ M
    change C.dimension =
      P.simpleDimensionMap hT hQ (pathModuleDimension (arrowPathModule K.restrict)) at hc
    rw [arrowPathModule_dimension] at hc
    have hk : (fun v ↦ Module.finrank k (K.carrier v)) = d := funext hK
    rw [hk] at hc
    exact hc
  refine ⟨Subrep.range f, fun v ↦ ?_⟩
  change Module.finrank k (LinearMap.range (f.val v)) = P.simpleDimensionMap hT hQ d v
  rw [LinearMap.finrank_range_of_inj (hf v)]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using congrFun hC v

/-- An actual old perpendicular realization, including all subobject dimensions, always exists. -/
theorem exists_preimage_with_subrep_lift {a' : P.Vertex → ℕ} (A' : CoordRep k P.Vertex a') :
    ∃ B : PerpendicularRepresentation E,
      B.dimension = P.simpleDimensionMap hT hQ a' ∧
        ∀ d, HasSubrepOfDim A' d →
          HasSubrepOfDim B.representation (P.simpleDimensionMap hT hQ d) := by
  let F := P.perpendicularPathEquivalence hT hQ
  let M := arrowPathModule A'
  let B := F.inverse.obj M
  refine ⟨B, ?_, P.subrep_dimension_lift hT hQ A' B (F.counitIso.app M).symm⟩
  have h := P.inverseModule_dimension hT hQ M
  change B.dimension = P.simpleDimensionMap hT hQ (pathModuleDimension (arrowPathModule A')) at h
  rw [arrowPathModule_dimension] at h
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
