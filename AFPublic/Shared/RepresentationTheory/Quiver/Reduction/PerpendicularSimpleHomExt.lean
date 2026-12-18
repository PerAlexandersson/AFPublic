/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathModuleCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import TauCeti.CategoryTheory.Linear.FullyFaithful
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions

/-! # Hom and Ext between the actual perpendicular simples -/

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

include hT hQ

open scoped Classical in
/-- Hom between finite vertex-simple modules has the Kronecker-delta dimension. -/
theorem vertexSimple_hom_finrank (i j : P.Vertex) :
    Module.finrank k (vertexSimpleModuleFG k P.Vertex i ⟶
      vertexSimpleModuleFG k P.Vertex j) = if i = j then 1 else 0 := by
  classical
  let : FiniteDimensional k (pathAlgebra k P.Vertex) :=
    finiteDimensional_pathAlgebra_of_isAcyclic k P.Vertex (P.isAcyclic hT hQ)
  let M := vertexSimpleModuleFG k P.Vertex i
  let N := vertexSimpleModuleFG k P.Vertex j
  let A := pathModuleCoordinateRep M
  let B := pathModuleCoordinateRep N
  have hVM : Module.finrank k
      (VertexMaps k P.Vertex (fun v ↦ Fin (pathModuleDimension M v) → k)
        (fun v ↦ Fin (pathModuleDimension N v) → k)) = if i = j then 1 else 0 := by
    rw [finrank_vertexMaps]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simp only [M, N, pathModuleDimension_vertexSimple]
    simp [Pi.single_apply, eq_comm]
  have hle : Module.finrank k (homSpace A B) ≤ if i = j then 1 else 0 := by
    exact (Submodule.finrank_le _).trans_eq hVM
  have hr := (pathModuleCoordinateHomEquiv M N).finrank_eq
  by_cases hij : i = j
  · subst j
    have hdim : pathModuleDimension M ≠ 0 := by
      rw [pathModuleDimension_vertexSimple]
      intro hz
      have h := congrFun hz i
      simp at h
    have hid := homSpaceId_ne_zero_of_dimension_ne_zero A hdim
    have hpos : 0 < Module.finrank k (homSpace A A) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨homSpaceId A, hid⟩
    simp only [ite_true] at hle ⊢
    change Module.finrank k (M ⟶ M) = 1
    change Module.finrank k (M ⟶ M) = Module.finrank k (homSpace A A) at hr
    change Module.finrank k (homSpace A A) ≤ 1 at hle
    rw [hr]
    exact Nat.le_antisymm hle hpos
  · simp only [ite_eq_right hij] at hle ⊢
    exact hr.trans (Nat.eq_zero_of_le_zero hle)

open scoped Classical in
/-- Actual old simple preimages have exactly the Schur delta Hom dimensions. -/
theorem simpleObject_hom_finrank (i j : P.Vertex) :
    Module.finrank k (homSpace (P.simpleObject hT hQ i).representation
      (P.simpleObject hT hQ j).representation) = if i = j then 1 else 0 := by
  let F := P.perpendicularPathEquivalence hT hQ
  let η := (F.functor.homLinearEquiv k (P.simpleObject hT hQ i)
    (P.simpleObject hT hQ j)).trans
      (Linear.homCongr k (P.simpleObjectIso hT hQ i) (P.simpleObjectIso hT hQ j))
  exact η.finrank_eq.trans (P.vertexSimple_hom_finrank hT hQ i j)

/-- Ext between the old simple preimages is indexed by the actual new arrows. -/
theorem simpleObject_ext_finrank (i j : P.Vertex) :
    Module.finrank k (extSpace (P.simpleObject hT hQ i).representation
      (P.simpleObject hT hQ j).representation) = Fintype.card (i ⟶ j) := by
  classical
  have h := finrank_homSpace_sub_finrank_extSpace
    (P.simpleObject hT hQ i).representation (P.simpleObject hT hQ j).representation
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    P.simpleObject_hom_finrank hT hQ] at h
  have he := P.simpleDimensionMapZ_euler_isometry hT hQ
    (Pi.single i 1) (Pi.single j 1)
  have hs (v : P.Vertex) : P.simpleDimensionMapZ hT hQ (Pi.single v 1) =
      fun w ↦ ((P.simpleObject hT hQ v).dimension w : ℤ) := by
    ext w
    simp [simpleDimensionMapZ_apply, Pi.single_apply]
  rw [hs, hs] at he
  rw [← he] at h
  have hv : eulerForm P.Vertex (Pi.single i 1) (Pi.single j 1) =
      (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
    simp [eulerForm, Pi.single_apply, eq_comm]
  rw [hv] at h
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Nat.cast_one] at h
    exact_mod_cast sub_right_inj.mp h
  · simp only [hij, ite_false, Nat.cast_zero] at h
    exact_mod_cast sub_right_inj.mp h

/-- Constant linear Ext coordinates, with one coordinate for each actual new arrow. -/
def simpleExtCoordinates (i j : P.Vertex) :
    extSpace (P.simpleObject hT hQ i).representation
      (P.simpleObject hT hQ j).representation ≃ₗ[k] ((i ⟶ j) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [P.simpleObject_ext_finrank hT hQ]; simp)

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
