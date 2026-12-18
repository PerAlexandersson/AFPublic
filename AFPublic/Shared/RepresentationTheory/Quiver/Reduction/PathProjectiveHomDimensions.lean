/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Finite
import TauCeti.CategoryTheory.Linear.FullyFaithful
import Mathlib.Tactic
import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.ExtEuler
import TauCeti.Algebra.Category.FGModuleCat.Projective
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import TauCeti.RepresentationTheory.Quiver.EulerForm
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.SimpleBasis

/-!
# Hom dimensions from projectives over a finite acyclic path algebra

## Main declarations

* `pathProjective_hom_euler`: the actual projective Hom dimension is the Euler pairing.
* `pathProjective_hom_dimension_sum`: its expansion on actual vertex-simple modules.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
TauCeti `RepresentationTheory/GrothendieckGroup/Quiver/ExtEuler.lean`, d91980bd (Apache-2.0),
supplies the module Euler calculation. No composition-series transport is assumed.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable [FiniteDimensional k (pathAlgebra k Q)]

/-- Actual vertex dimensions of a finite path-algebra module. -/
def pathModuleDimension (N : FGModuleCat.{0} (pathAlgebra k Q)) : Q → ℕ :=
  dimVector ((quiverRepFunctor k Q).obj N.obj)

/-- The full-subcategory Hom wrapper preserves the actual base-field vector space. -/
def finitePathHomEquiv (M N : FGModuleCat.{0} (pathAlgebra k Q)) :
    (M ⟶ N) ≃ₗ[k] (M.obj ⟶ N.obj) where
  toFun f := f.hom
  invFun f := CategoryTheory.ObjectProperty.homMk f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional k (pathAlgebra k Q)] in
/-- The arrow-count conventions of the two existing Euler forms agree. -/
theorem tauCeti_eulerForm_eq (x y : Q → ℤ) : TauCeti.eulerForm Q x y = eulerForm Q x y := by
  exact TauCeti.eulerForm_eq_sum_card Q x y

/-- The Hom dimension from an actual projective finite module is the Euler pairing. -/
theorem pathProjective_hom_euler (M N : FGModuleCat.{0} (pathAlgebra k Q)) [Projective M] :
    (Module.finrank k (M ⟶ N) : ℤ) = eulerForm Q
      (fun i ↦ (pathModuleDimension M i : ℤ)) (fun i ↦ (pathModuleDimension N i : ℤ)) := by
  let : Module.Projective (pathAlgebra k Q) M := FGModuleCat.moduleProjective_of_projective M
  let : FiniteDimensional k M.obj := Module.Finite.trans (pathAlgebra k Q) M.obj
  let : FiniteDimensional k N.obj := Module.Finite.trans (pathAlgebra k Q) N.obj
  have h := isEulerAdmissible_of_projective k M.obj N.obj
  have he := extEuler_eq_eulerForm_dimVector k Q M.obj N.obj h
  rw [extEuler_projective k h, tauCeti_eulerForm_eq] at he
  have hdim : Module.finrank k (M ⟶ N) = Module.finrank k (M.obj ⟶ N.obj) :=
    (finitePathHomEquiv M N).finrank_eq
  exact (congrArg (fun n : ℕ ↦ (n : ℤ)) hdim).trans he

omit [FiniteDimensional k (pathAlgebra k Q)] in
/-- Expand the right Euler argument on the ordinary integral coordinate basis. -/
theorem eulerForm_right_basis [DecidableEq Q] (x y : Q → ℤ) :
    eulerForm Q x y = ∑ i, y i * eulerForm Q x (Pi.single i 1) := by
  have hy : y = fun v ↦ ∑ i, y i * (Pi.single i (1 : ℤ) : Q → ℤ) v := by
    ext v
    simp [Pi.single_apply]
  calc
    eulerForm Q x y = eulerForm Q x (fun v ↦ ∑ i, y i * (Pi.single i (1 : ℤ) : Q → ℤ) v) :=
      congrArg (eulerForm Q x) hy
    _ = ∑ i, y i * eulerForm Q x (Pi.single i 1) := by
      rw [eulerForm_sum_right]
      simp_rw [eulerForm_mul_right]

omit [∀ i j : Q, Fintype (i ⟶ j)] [FiniteDimensional k (pathAlgebra k Q)] in
/-- The actual vertex-simple module has its advertised coordinate dimension. -/
theorem pathModuleDimension_vertexSimple [DecidableEq Q] (i : Q) :
    pathModuleDimension (vertexSimpleModuleFG k Q i) = Pi.single i 1 := by
  exact (dimVector_eq_of_iso (vertexSimpleModuleIso k Q i)).trans (dimVector_simpleRep i)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Hom dimensions from a projective are determined by its actual Hom spaces to vertex simples. -/
theorem pathProjective_hom_dimension_sum [∀ i j : Q, Finite (i ⟶ j)]
    (M N : FGModuleCat.{0} (pathAlgebra k Q))
    [Projective M] :
    Module.finrank k (M ⟶ N) = ∑ i, pathModuleDimension N i *
      Module.finrank k (M ⟶ vertexSimpleModuleFG k Q i) := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite _
  have hSi (i : Q) : (fun v ↦ (pathModuleDimension (vertexSimpleModuleFG k Q i) v : ℤ)) =
      Pi.single i 1 := by
    rw [pathModuleDimension_vertexSimple]
    ext v
    simp [Pi.single_apply]
  have h := pathProjective_hom_euler M N
  rw [eulerForm_right_basis] at h
  simp_rw [← hSi, ← pathProjective_hom_euler] at h
  exact_mod_cast h

end Quiver.RepSpace.Reduction
