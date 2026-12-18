/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Comparison of arrow representations with the path-functor category

## Main declarations

* `arrowRepresentation`: the actual arrow maps of a path-functor representation.
* `quiverArrowHomEquiv`: the actual linear comparison of morphisms.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular category.
TauCeti `RepresentationTheory/Quiver/Representation/AsModule.lean`, d91980bd (Apache-2.0),
supplies the path-module equivalence. Arrow commutation extends to all paths by induction.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {k Q : Type} [Field k] [Quiver.{0} Q]

/-- The actual arrow maps underlying a path-functor representation. -/
def arrowRepresentation (M : TauCeti.QuiverRep k Q) :
    RepSpace k Q (fun v ↦ (M.obj v : Type)) :=
  fun _ _ a ↦ (M.map a.toPath).hom

/-- Functorial path action appends an arrow by composing its actual arrow map. -/
theorem quiverRep_map_cons (M : TauCeti.QuiverRep k Q) {i j l : Q}
    (p : _root_.Quiver.Path i j) (a : j ⟶ l) :
    M.map (p.cons a) = M.map p ≫ M.map a.toPath := by
  have h := M.map_comp p a.toPath
  change M.map (p.comp a.toPath) = M.map p ≫ M.map a.toPath at h
  simpa only [Quiver.Path.comp_toPath_eq_cons] using h

/-- Commutation with the arrow maps is exactly naturality on every actual path. -/
def quiverArrowHomEquiv (M N : TauCeti.QuiverRep k Q) :
    homSpace (arrowRepresentation M) (arrowRepresentation N) ≃ₗ[k] (M ⟶ N) where
  toFun f := {
    app v := ModuleCat.ofHom (f.val v)
    naturality {i j} p := by
      change Q at i j
      change _root_.Quiver.Path i j at p
      induction p with
      | nil => simp only [TauCeti.QuiverRep.map_nil, Category.id_comp, Category.comp_id]
      | cons p a ih =>
        have ha : M.map a.toPath ≫ ModuleCat.ofHom (f.val _) =
            ModuleCat.ofHom (f.val _) ≫ N.map a.toPath := by
          apply ModuleCat.hom_ext
          exact ((mem_homSpace _ _ _).mp f.property _ _ a).symm
        rw [quiverRep_map_cons, quiverRep_map_cons, Category.assoc, ha,
          ← Category.assoc, ih, Category.assoc] }
  invFun f := ⟨fun v ↦ (f.app v).hom, by
    rw [mem_homSpace]
    intro i j a
    exact (ModuleCat.hom_ext_iff.mp (f.naturality a.toPath)).symm⟩
  left_inv f := rfl
  right_inv f := by
    apply NatTrans.ext
    funext v
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Quiver.RepSpace.Reduction
