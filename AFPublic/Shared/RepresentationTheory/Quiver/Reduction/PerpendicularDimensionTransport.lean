/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathProjectiveHomDimensions
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Adjunction.Additive
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveModules
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAbelianCategory
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleSums
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveRetracts

/-!
# Dimension transport for every actual perpendicular object

## Main declarations

* `vertexEvaluationProjective`: actual relative projectives representing old vertex evaluation.
* `PerpendicularBasicPresentation.transportDimension`: actual dimensions after the equivalence.
* `PerpendicularBasicPresentation.simpleDimensionMap_transportDimension`: exact dimension recovery.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
We calculate old vertex dimensions by Hom from projectives and the proved path-algebra Euler
identity. This proves dimension transport without assuming a composition-series comparison.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual universal extension at v represents vertex evaluation and is projective. -/
def vertexEvaluationProjective
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (v : Q) : PerpendicularProjectiveObject E where
  dimension := (T v).q
  representation := (T v).total
  hom_zero := (hT v).1
  ext_zero := (hT v).2
  relative_projective b B hH hExt := by
    let _ (i : Q) : Finite (_root_.Quiver.Path v i) := finite_paths_of_height hQ v i
    exact (T v).ext_subsingleton B hH hExt

/-- The actual Hom space out of this object has the dimension of the old vertex space. -/
theorem vertexEvaluationProjective_hom_finrank
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (v : Q) (B : PerpendicularRepresentation E) :
    Module.finrank k ((vertexEvaluationProjective E T hT hQ v).asObject ⟶ B) = B.dimension v := by
  exact ((T v).homEquiv B.representation B.hom_zero B.ext_zero).finrank_eq.trans (by simp)

namespace PerpendicularBasicPresentation

variable {E T} (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The constructed equivalence also preserves addition on actual morphisms. -/
instance perpendicularPathEquivalence_additive :
    (P.perpendicularPathEquivalence hT hQ).functor.Additive := by
  let : Abelian (PerpendicularRepresentation E) := perpendicularRepresentationAbelian E T hT
  infer_instance

/-- The actual new vertex dimensions of an old perpendicular object. -/
def transportDimension (B : PerpendicularRepresentation E) : P.Vertex → ℕ :=
  pathModuleDimension ((P.perpendicularPathEquivalence hT hQ).functor.obj B)

/-- Recover all old dimensions from the actual new simple dimensions, for EVERY old
perpendicular object. In particular, this proves the nonnegative-cone converse on actual objects. -/
theorem simpleDimensionMap_transportDimension (B : PerpendicularRepresentation E) :
    P.simpleDimensionMap hT hQ (P.transportDimension hT hQ B) = B.dimension := by
  let : FiniteDimensional k (pathAlgebra k P.Vertex) :=
    finiteDimensional_pathAlgebra_of_isAcyclic k P.Vertex (P.isAcyclic hT hQ)
  let F := P.perpendicularPathEquivalence hT hQ
  ext v
  let V := vertexEvaluationProjective E T hT hQ v
  let : Projective V.asObject := V.projective
  let : Projective (F.functor.obj V.asObject) := (F.map_projective_iff V.asObject).mpr V.projective
  have hN : Module.finrank k (F.functor.obj V.asObject ⟶ F.functor.obj B) = B.dimension v :=
    (F.functor.homLinearEquiv k V.asObject B).finrank_eq.symm.trans
      (vertexEvaluationProjective_hom_finrank E T hT hQ v B)
  have hS (i : P.Vertex) :
      Module.finrank k (F.functor.obj V.asObject ⟶ vertexSimpleModuleFG k P.Vertex i) =
        (P.simpleObject hT hQ i).dimension v := by
    let η := (F.functor.homLinearEquiv k V.asObject (P.simpleObject hT hQ i)).trans
      (Linear.homCongr k (Iso.refl _) (P.simpleObjectIso hT hQ i))
    exact η.finrank_eq.symm.trans
      (vertexEvaluationProjective_hom_finrank E T hT hQ v (P.simpleObject hT hQ i))
  have h := pathProjective_hom_dimension_sum (F.functor.obj V.asObject) (F.functor.obj B)
  simp_rw [hN, hS] at h
  exact h.symm

/-- The actual dimension recovery also holds integrally under the constructed integral map. -/
theorem simpleDimensionMapZ_transportDimension (B : PerpendicularRepresentation E) :
    P.simpleDimensionMapZ hT hQ (fun i ↦ (P.transportDimension hT hQ B i : ℤ)) =
      fun v ↦ (B.dimension v : ℤ) := by
  rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_transportDimension]

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
