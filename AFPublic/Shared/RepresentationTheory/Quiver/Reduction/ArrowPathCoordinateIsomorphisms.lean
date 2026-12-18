/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteArrowModules
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathModuleCoordinates
import Mathlib.Tactic

/-!
# Actual coordinate comparison isomorphisms for finite path modules

## Main declarations

* `arrowPathComparisonIso`: recover a path representation from its actual arrows.
* `arrowPathTransportIso`: an actual change of vertex coordinates induces a path isomorphism.
* `arrowPathModuleCoordinateIso`: the finite module of the chosen coordinate representation
  is canonically isomorphic to the original finite path module.

Source: companion revision 6b849680, `models-proposition-1`, subobject-transport paragraph.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]

/-- Path commutation recovers the original path action, with identity vertex maps. -/
def arrowPathComparisonIso (M : TauCeti.QuiverRep k Q) :
    arrowPathRepresentation (arrowRepresentation M) ≅ M where
  hom := quiverArrowHomEquiv _ _ ⟨fun _ ↦ LinearMap.id, by
    rw [arrowRepresentation_arrowPathRepresentation]
    rw [mem_homSpace]
    intros
    exact (LinearMap.comp_id _).trans (LinearMap.id_comp _).symm⟩
  inv := quiverArrowHomEquiv _ _ ⟨fun _ ↦ LinearMap.id, by
    rw [arrowRepresentation_arrowPathRepresentation]
    rw [mem_homSpace]
    intros
    exact (LinearMap.comp_id _).trans (LinearMap.id_comp _).symm⟩
  hom_inv_id := by ext v; rfl
  inv_hom_id := by ext v; rfl

variable {V W : Q → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]

/-- Actual vertex coordinates give an isomorphism of the path representations. -/
def arrowPathTransportIso (s : ∀ v, V v ≃ₗ[k] W v) (A : RepSpace k Q V) :
    arrowPathRepresentation (transport s A) ≅ arrowPathRepresentation A where
  hom := arrowPathNatMap ⟨fun v ↦ (s v).symm.toLinearMap, by
    rw [mem_homSpace]
    intro v w a
    refine LinearMap.ext fun x ↦ ?_
    simp [transport, LinearMap.comp_apply]⟩
  inv := arrowPathNatMap ⟨fun v ↦ (s v).toLinearMap, by
    rw [mem_homSpace]
    intro v w a
    refine LinearMap.ext fun x ↦ ?_
    simp [transport, LinearMap.comp_apply]⟩
  hom_inv_id := by
    apply NatTrans.ext
    funext v
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    exact (s v).apply_symm_apply x
  inv_hom_id := by
    apply NatTrans.ext
    funext v
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    exact (s v).symm_apply_apply x

variable [FiniteDimensional k (pathAlgebra k Q)]

/-- The actual coordinate representation reconstructs the original finite module. -/
def arrowPathModuleCoordinateIso (M : FGModuleCat.{0} (pathAlgebra k Q)) :
    arrowPathModule (pathModuleCoordinateRep M) ≅ M := by
  let R := (quiverRepFunctor k Q).obj M.obj
  let η := (arrowPathTransportIso (pathModuleCoordinates M) (arrowRepresentation R)).trans
    (arrowPathComparisonIso R)
  let η' := (quiverRepEquivalence k Q).functor.mapIso η
  have hr : (quiverRepEquivalence k Q).functor.obj R ≅ M.obj := by
    dsimp [R]
    rw [← quiverRepEquivalence_inverse]
    exact (quiverRepEquivalence k Q).counitIso.app M.obj
  let ζ := η'.trans hr
  refine {
    hom := (finitePathHomEquiv _ _).symm ζ.hom
    inv := (finitePathHomEquiv _ _).symm ζ.inv
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply (forget₂ (FGModuleCat.{0} (pathAlgebra k Q))
      (ModuleCat.{0} (pathAlgebra k Q))).map_injective
    exact ζ.hom_inv_id
  · apply (forget₂ (FGModuleCat.{0} (pathAlgebra k Q))
      (ModuleCat.{0} (pathAlgebra k Q))).map_injective
    exact ζ.inv_hom_id

end Quiver.RepSpace.Reduction
