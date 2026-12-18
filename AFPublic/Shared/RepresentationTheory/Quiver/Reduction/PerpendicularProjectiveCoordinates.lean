/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport
import TauCeti.CategoryTheory.Linear.FullyFaithful
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveRetracts
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# Actual projective preimages give integral coordinates and injectivity

## Main declarations

* `PerpendicularBasicPresentation.projectiveObject`: actual old preimages of vertex projectives.
* `PerpendicularBasicPresentation.projectiveObject_euler_dimension`: actual Euler evaluation.
* `PerpendicularBasicPresentation.simpleDimensionMapZ_injective`: integral lattice injectivity.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
We use actual projectives and proved coordinate Ext vanishing rather than an assumed Euler isometry.
-/

@[expose] public section

noncomputable section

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

/-- The actual old preimage of a finite new vertex projective. -/
def projectiveObject (i : P.Vertex) : PerpendicularRepresentation E :=
  (P.perpendicularPathEquivalence hT hQ).inverse.obj (vertexProjectiveModuleFG k P.Vertex i)

/-- The chosen projective preimage is categorically projective. -/
theorem projectiveObject_projective (i : P.Vertex) : Projective (P.projectiveObject hT hQ i) :=
  ((P.perpendicularPathEquivalence hT hQ).symm.map_projective_iff _).mpr inferInstance

/-- The actual new dimensions of a simple preimage are the standard coordinate vector. -/
theorem transportDimension_simpleObject [DecidableEq P.Vertex] (i : P.Vertex) :
    P.transportDimension hT hQ (P.simpleObject hT hQ i) = Pi.single i 1 := by
  let η := (quiverRepFunctor k P.Vertex).mapIso
    ((forget₂ (FGModuleCat.{0} (pathAlgebra k P.Vertex)) (ModuleCat.{0} _)).mapIso
      (P.simpleObjectIso hT hQ i))
  exact (dimVector_eq_of_iso η).trans (pathModuleDimension_vertexSimple i)

/-- Old Euler pairing against a projective preimage is evaluation at its new vertex. -/
theorem projectiveObject_euler_dimension (i : P.Vertex) (B : PerpendicularRepresentation E) :
    eulerForm Q (fun v ↦ ((P.projectiveObject hT hQ i).dimension v : ℤ))
      (fun v ↦ (B.dimension v : ℤ)) = P.transportDimension hT hQ B i := by
  let F := P.perpendicularPathEquivalence hT hQ
  let A := P.projectiveObject hT hQ i
  let : Projective A := P.projectiveObject_projective hT hQ i
  let := relative_projective_of_projective E T hT hQ A B
  let η := (F.functor.homLinearEquiv k A B).trans
    (Linear.homCongr k (F.counitIso.app (vertexProjectiveModuleFG k P.Vertex i)) (Iso.refl _))
  have hmodule : Module.finrank k
      ((vertexProjectiveModuleFG k P.Vertex i).obj ⟶ (F.functor.obj B).obj) =
        P.transportDimension hT hQ B i := by
    rw [vertexProjectiveModuleFG_obj]
    exact finrank_hom_indecProjModule k P.Vertex i (F.functor.obj B).obj
  have hH : Module.finrank k (A ⟶ B) = P.transportDimension hT hQ B i :=
    η.finrank_eq.trans ((finitePathHomEquiv _ _).finrank_eq.trans
      hmodule)
  have h := finrank_homSpace_sub_finrank_extSpace A.representation B.representation
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h.symm.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) hH)

/-- Pairing against projective preimages reads off EVERY integral simple coordinate. -/
theorem projectiveObject_euler_simpleDimensionMapZ (i : P.Vertex) (x : P.Vertex → ℤ) :
    eulerForm Q (fun v ↦ ((P.projectiveObject hT hQ i).dimension v : ℤ))
      (P.simpleDimensionMapZ hT hQ x) = x i := by
  classical
  change eulerForm Q (fun v ↦ ((P.projectiveObject hT hQ i).dimension v : ℤ))
    (fun v ↦ ∑ j, x j * ((P.simpleObject hT hQ j).dimension v : ℤ)) = x i
  rw [eulerForm_sum_right]
  simp_rw [eulerForm_mul_right, P.projectiveObject_euler_dimension hT hQ,
    P.transportDimension_simpleObject hT hQ]
  simp [Pi.single_apply]

/-- The constructed integral map is injective, with actual Euler coordinate functionals. -/
theorem simpleDimensionMapZ_injective : Function.Injective (P.simpleDimensionMapZ hT hQ) := by
  intro x y hxy
  ext i
  rw [← P.projectiveObject_euler_simpleDimensionMapZ hT hQ i x,
    ← P.projectiveObject_euler_simpleDimensionMapZ hT hQ i y, hxy]

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
