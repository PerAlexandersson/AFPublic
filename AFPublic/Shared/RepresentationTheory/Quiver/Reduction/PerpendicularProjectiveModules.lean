/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveMorphismLifting
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEpimorphisms
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularFiniteModuleEquivalence
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveResolution
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSubobjects
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAbelianCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Relative quiver projectives give actual projective end-algebra modules

## Main declarations

* `PerpendicularProjectiveObject.asObject`: the actual coordinate categorical object.
* `PerpendicularProjectiveObject.ext_subrepresentation`: relative projectivity on finite
  coordinate objects also applies to the actual subspace representation.
* `PerpendicularProjectiveObject.projective`: categorical projectivity, using actual lifts.
* `PerpendicularProjectiveObject.homModule_projective`: actual module projectivity.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular-category
paragraph. The finite-module projectivity conversion uses TauCeti
`Algebra/Category/FGModuleCat/Projective.lean`, d91980bd (Apache-2.0).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e}

namespace PerpendicularProjectiveObject

/-- The projective record already contains every field of the categorical object. -/
def asObject (P : PerpendicularProjectiveObject E) : PerpendicularRepresentation E :=
  ⟨P.dimension, P.representation, P.hom_zero, P.ext_zero⟩

/-- Relative projectivity applies to actual subspaces after a proved coordinate change. -/
theorem ext_subrepresentation (P : PerpendicularProjectiveObject E) {b : Q → ℕ}
    {B : CoordRep k Q b} (K : Subrep B)
    (hH : Subsingleton (homSpace E K.restrict)) (hExt : Subsingleton (extSpace E K.restrict)) :
    Subsingleton (extSpace P.representation K.restrict) := by
  let s := fun i ↦
    finiteVertexCoordinates (k := k) (V := fun i ↦ K.carrier i) i
  obtain ⟨hCH, hCE⟩ := perpendicular_transport_coordinates E K.restrict s hH hExt
  let _ := P.relative_projective _ (transport s K.restrict) hCH hCE
  have hd := finrank_extSpace_transport
    (fun i ↦ LinearEquiv.refl k (Fin (P.dimension i) → k)) s P.representation K.restrict
  have hp : transport (fun i ↦ LinearEquiv.refl k (Fin (P.dimension i) → k))
      P.representation = P.representation := by
    exact Quiver.RepSpace.ext fun i j c ↦ LinearMap.ext fun x ↦ rfl
  rw [hp] at hd
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [hd]
  exact Module.finrank_zero_of_subsingleton

/-- The record's relative Ext vanishing gives actual categorical projectivity. -/
theorem projective (P : PerpendicularProjectiveObject E) : Projective P.asObject where
  factors {A B} g f _ := by
    have hf := (perpendicular_epi_iff_vertex_surjective E f).mp inferInstance
    obtain ⟨hKH, hKE⟩ := (perpendicular_kernel_range_quotient E
      A.representation B.representation f A.hom_zero A.ext_zero B.hom_zero B.ext_zero).1
    have hExt := P.ext_subrepresentation (Subrep.ker f) hKH hKE
    exact homComp_surjective_of_ext_kernel
      A.representation B.representation f hf P.representation hExt g

/-- Its actual Hom module is projective over the actual opposite endomorphism algebra. -/
theorem homModule_projective (P : PerpendicularProjectiveObject E)
    (T : ∀ v, UniversalProjectiveExtension E v)
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) :
    Module.Projective (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
      (homSpace (fixedPerpendicularGenerator E T) P.representation) := by
  let F := perpendicularFiniteModuleEquivalence E T hT
  let _ := P.projective
  let _ : Projective (F.functor.obj P.asObject) :=
    (F.map_projective_iff P.asObject).mpr P.projective
  exact FGModuleCat.moduleProjective_of_projective (F.functor.obj P.asObject)

end PerpendicularProjectiveObject

end Quiver.RepSpace.Reduction
