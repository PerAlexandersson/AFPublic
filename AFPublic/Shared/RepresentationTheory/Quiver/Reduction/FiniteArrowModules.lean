/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CoordinatePathModules
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Tactic
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

/-!
# Actual finite path modules on arbitrary finite vertex vector spaces

## Main declarations

* `arrowPathRepresentation`, `arrowPathModule`: the actual path action, with no vertex-basis choice.
* `arrowPathModule_dimension`: its actual vertex dimensions.
* `arrowPathModuleMap_mono`: vertexwise injective maps give categorical module subobjects.

Source: companion revision 6b849680, `models-proposition-1`, subobject-transport paragraph.
TauCeti `RepresentationTheory/Quiver/Representation/FiniteDimensional.lean`, d91980bd,
supplies finiteness of the constructed module (Apache-2.0).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable {V W : Q → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]

/-- Extend the actual arrow maps along paths, retaining the actual vertex spaces. -/
def arrowPathRepresentation (A : RepSpace k Q V) : TauCeti.QuiverRep k Q :=
  Paths.lift { obj v := ModuleCat.of k (V v), map c := ModuleCat.ofHom (A _ _ c) }

omit [Finite Q] in
/-- The extension has precisely the given arrow action. -/
theorem arrowRepresentation_arrowPathRepresentation (A : RepSpace k Q V) :
    arrowRepresentation (arrowPathRepresentation A) = A := by
  refine Quiver.RepSpace.ext fun i j c ↦ ?_
  simp only [arrowRepresentation, arrowPathRepresentation, Paths.lift_toPath]
  rfl

/-- A commuting arrow-map family gives the actual natural transformation on paths. -/
def arrowPathNatMap {A : RepSpace k Q V} {B : RepSpace k Q W} (f : homSpace A B) :
    arrowPathRepresentation A ⟶ arrowPathRepresentation B :=
  quiverArrowHomEquiv _ _ ⟨f.val, by
    rw [arrowRepresentation_arrowPathRepresentation, arrowRepresentation_arrowPathRepresentation]
    exact f.property⟩

omit [Finite Q] in
/-- Vertexwise injections remain monomorphisms after extending the action to all paths. -/
theorem arrowPathNatMap_mono {A : RepSpace k Q V} {B : RepSpace k Q W} (f : homSpace A B)
    (hf : ∀ v, Function.Injective (f.val v)) : Mono (arrowPathNatMap f) := by
  let _ (v : Paths Q) : Mono ((arrowPathNatMap f).app v) :=
    (ModuleCat.mono_iff_injective _).mpr (hf v)
  exact NatTrans.mono_of_mono_app _

variable [∀ v, FiniteDimensional k (V v)] [∀ v, FiniteDimensional k (W v)]

/-- The actual finite path module of an arbitrary pointwise finite arrow representation. -/
def arrowPathModule (A : RepSpace k Q V) : FGModuleCat.{0} (pathAlgebra k Q) :=
  ⟨(quiverRepEquivalence k Q).functor.obj (arrowPathRepresentation A),
    module_finite_pathAlgebra_quiverRepEquivalenceFunctorObj_of_isFinDim k Q _
      (by rw [isFinDim_iff]; intro v; change FiniteDimensional k (V v); infer_instance)⟩

/-- The constructed path module retains the original representation, up to the canonical unit. -/
def arrowPathModuleIso (A : RepSpace k Q V) :
    (quiverRepFunctor k Q).obj (arrowPathModule A).obj ≅ arrowPathRepresentation A := by
  rw [← quiverRepEquivalence_inverse]
  exact ((quiverRepEquivalence k Q).unitIso.app (arrowPathRepresentation A)).symm

/-- Its actual vertex dimensions are the ranks of the original vertex spaces. -/
theorem arrowPathModule_dimension (A : RepSpace k Q V) :
    pathModuleDimension (arrowPathModule A) = fun v ↦ Module.finrank k (V v) := by
  rw [pathModuleDimension, dimVector_eq_of_iso (arrowPathModuleIso A)]
  ext v
  rw [dimVector_apply]
  rfl

/-- The actual map of finite path modules induced by the given arrow morphism. -/
def arrowPathModuleMap {A : RepSpace k Q V} {B : RepSpace k Q W} (f : homSpace A B) :
    arrowPathModule A ⟶ arrowPathModule B :=
  (finitePathHomEquiv _ _).symm ((quiverRepEquivalence k Q).functor.map (arrowPathNatMap f))

/-- Pointwise injective morphisms give actual categorical subobjects of finite path modules. -/
theorem arrowPathModuleMap_mono {A : RepSpace k Q V} {B : RepSpace k Q W} (f : homSpace A B)
    (hf : ∀ v, Function.Injective (f.val v)) : Mono (arrowPathModuleMap f) := by
  let _ := arrowPathNatMap_mono f hf
  have hm : Mono ((forget₂ (FGModuleCat.{0} (pathAlgebra k Q))
      (ModuleCat.{0} (pathAlgebra k Q))).map (arrowPathModuleMap f)) := by
    change Mono ((quiverRepEquivalence k Q).functor.map (arrowPathNatMap f))
    infer_instance
  exact (forget₂ (FGModuleCat.{0} (pathAlgebra k Q))
    (ModuleCat.{0} (pathAlgebra k Q))).mono_of_mono_map hm

end Quiver.RepSpace.Reduction
