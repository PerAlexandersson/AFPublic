/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.CategoryTheory.Linear.FullyFaithful
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CoordinatePathModules
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathModuleCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleSums
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation

/-!
# Generic Hom preservation for the actual perpendicular category

## Main declarations

* `generically_fixed_perpendicular_of_exists`: an actual perpendicular point gives a principal open.
* `PerpendicularBasicPresentation.simpleDimensionMap_genericHom`: both generic Hom minima agree.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph;
blueprint issue142-7602757830, section 6.2. We construct actual coordinate path modules in both
directions and intersect actual generic loci. No family-equivalence or generic-minimum provider
is assumed for this comparison.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- An actual perpendicular point makes the fixed-source perpendicular condition generic. -/
theorem generically_fixed_perpendicular_of_exists {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    MvPolynomial.Generically k fun x : RepVar b → k ↦
      Subsingleton (homSpace E ((arrowCoords b b k).symm x)) ∧
        Subsingleton (extSpace E ((arrowCoords b b k).symm x)) := by
  classical
  let := hH
  let := hExt
  have hz : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 := by
    have h := finrank_homSpace_sub_finrank_extSpace E B
    simpa only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
  have hc := card_VIdx_sub_card_AIdx (d := e) (e := b)
  let τ : AIdx e b ≃ VIdx e b := Fintype.equivOfCardEq (by lia)
  have hs : schofieldDet τ E B ≠ 0 :=
    (schofieldDet_ne_zero_iff τ E B).mpr (Submodule.subsingleton_iff_eq_bot.mp hH)
  refine ⟨schofieldPolyRight τ E, fun h ↦ hs ?_, fun x hx ↦ ?_⟩
  · rw [← eval_schofieldPolyRight, h, map_zero]
  · let X : CoordRep k Q b := (arrowCoords b b k).symm x
    have hdet : schofieldDet τ E X ≠ 0 := by
      rwa [← eval_schofieldPolyRight, LinearEquiv.apply_symm_apply]
    have hhom := (schofieldDet_ne_zero_iff τ E X).mp hdet
    exact ⟨Submodule.subsingleton_iff_eq_bot.mpr hhom,
      (homSpace_eq_bot_iff_subsingleton_extSpace E X (by
        simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hz)).mp hhom⟩

omit [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- An injective inclusion of variables pulls a generic property back to the larger affine space. -/
theorem generically_comp_injective {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    {P : (σ → k) → Prop} (h : MvPolynomial.Generically k P) :
    MvPolynomial.Generically k fun x : τ → k ↦ P (x ∘ f) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨MvPolynomial.rename f p, fun hz ↦ hp ?_, fun x hx ↦ hP _ ?_⟩
  · apply MvPolynomial.rename_injective f hf
    simpa using hz
  · simpa only [MvPolynomial.eval_rename] using hx

namespace PerpendicularBasicPresentation

variable {E} {T : ∀ v, UniversalProjectiveExtension E v} (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The actual natural map is injective because its integral extension is injective. -/
theorem simpleDimensionMap_injective : Function.Injective (P.simpleDimensionMap hT hQ) := by
  intro x y h
  have hz : (fun i ↦ (x i : ℤ)) = fun i ↦ (y i : ℤ) := by
    apply P.simpleDimensionMapZ_injective hT hQ
    rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_map_nat, h]
  ext i
  exact_mod_cast congrFun hz i

/-- Actual old objects give actual coordinate models of their transported path modules. -/
theorem genericHom_transportDimension_le (A B : PerpendicularRepresentation E) :
    genericHom (P.transportDimension hT hQ A) (P.transportDimension hT hQ B) k ≤
      Module.finrank k (A ⟶ B) := by
  let : FiniteDimensional k (pathAlgebra k P.Vertex) :=
    finiteDimensional_pathAlgebra_of_isAcyclic k P.Vertex (P.isAcyclic hT hQ)
  let F := P.perpendicularPathEquivalence hT hQ
  let η := (F.functor.homLinearEquiv k A B).trans
    (pathModuleCoordinateHomEquiv (F.functor.obj A) (F.functor.obj B))
  have h := genericHom_le (pathModuleCoordinateRep (F.functor.obj A))
    (pathModuleCoordinateRep (F.functor.obj B))
  rw [← η.finrank_eq] at h
  exact h

/-- The new generic minimum is at most the old minimum, attained with both old objects
inside the actual fixed perpendicular principal opens. -/
theorem genericHom_le_old [Infinite k] (x y : P.Vertex → ℕ) :
    genericHom x y k ≤ genericHom (P.simpleDimensionMap hT hQ x)
      (P.simpleDimensionMap hT hQ y) k := by
  let a := P.simpleDimensionMap hT hQ x
  let b := P.simpleDimensionMap hT hQ y
  obtain ⟨hAH, hAE⟩ := P.simpleSumRep_perp hT hQ x
  obtain ⟨hBH, hBE⟩ := P.simpleSumRep_perp hT hQ y
  have hA := generically_comp_injective
    (Sum.inl : RepVar a → RepVar a ⊕ RepVar b) Sum.inl_injective
    (generically_fixed_perpendicular_of_exists E (P.simpleSumRep hT hQ x) hAH hAE)
  have hB := generically_comp_injective
    (Sum.inr : RepVar b → RepVar a ⊕ RepVar b) Sum.inr_injective
    (generically_fixed_perpendicular_of_exists E (P.simpleSumRep hT hQ y) hBH hBE)
  obtain ⟨z, ⟨hzA, hzB⟩, hzHom⟩ :=
    ((hA.and hB).and (generically_homDimension_eq a b k)).exists_point
  let A : CoordRep k Q a := (arrowCoords a a k).symm (z ∘ Sum.inl)
  let B : CoordRep k Q b := (arrowCoords b b k).symm (z ∘ Sum.inr)
  let X : PerpendicularRepresentation E := ⟨a, A, hzA.1, hzA.2⟩
  let Y : PerpendicularRepresentation E := ⟨b, B, hzB.1, hzB.2⟩
  have hx : P.transportDimension hT hQ X = x :=
    P.simpleDimensionMap_injective hT hQ (P.simpleDimensionMap_transportDimension hT hQ X)
  have hy : P.transportDimension hT hQ Y = y :=
    P.simpleDimensionMap_injective hT hQ (P.simpleDimensionMap_transportDimension hT hQ Y)
  have hc : coords A B = z := by
    ext v
    cases v <;> simp [coords, A, B]
  have hmin : Module.finrank k (X ⟶ Y) = genericHom a b k := by
    change Module.finrank k (homSpace A B) = _
    rw [← homDimension_coords, hc]
    exact hzHom
  have h := P.genericHom_transportDimension_le hT hQ X Y
  rwa [hx, hy, hmin] at h

/-- Conversely, transport an actual new generic pair through actual finite path modules. -/
theorem old_genericHom_le [Infinite k] (x y : P.Vertex → ℕ) :
    genericHom (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ y) k ≤
      genericHom x y k := by
  let F := P.perpendicularPathEquivalence hT hQ
  obtain ⟨A, B, hHom, -⟩ := exists_pair_finrank_homSpace_extSpace_eq x y k
  let M := coordinatePathModule A
  let N := coordinatePathModule B
  let X := F.inverse.obj M
  let Y := F.inverse.obj N
  have hdim (Z : FGModuleCat.{0} (pathAlgebra k P.Vertex)) :
      P.transportDimension hT hQ (F.inverse.obj Z) = pathModuleDimension Z :=
    dimVector_eq_of_iso ((quiverRepFunctor k P.Vertex).mapIso
      ((forget₂ (FGModuleCat.{0} (pathAlgebra k P.Vertex))
        (ModuleCat.{0} (pathAlgebra k P.Vertex))).mapIso
        (F.counitIso.app Z)))
  have hx : X.dimension = P.simpleDimensionMap hT hQ x := by
    rw [← P.simpleDimensionMap_transportDimension hT hQ X, hdim,
      coordinatePathModule_dimension]
  have hy : Y.dimension = P.simpleDimensionMap hT hQ y := by
    rw [← P.simpleDimensionMap_transportDimension hT hQ Y, hdim,
      coordinatePathModule_dimension]
  let η := ((F.functor.homLinearEquiv k X Y).trans
    (Linear.homCongr k (F.counitIso.app M) (F.counitIso.app N))).trans
      (coordinatePathModuleHomEquiv A B).symm
  have h := genericHom_le X.representation Y.representation
  change genericHom X.dimension Y.dimension k ≤ Module.finrank k (X ⟶ Y) at h
  rw [hx, hy, η.finrank_eq, hHom] at h
  exact h

/-- The exact generic Hom comparison for the actual constructed dimension map. -/
theorem simpleDimensionMap_genericHom [Infinite k] (x y : P.Vertex → ℕ) :
    genericHom x y k = genericHom (P.simpleDimensionMap hT hQ x)
      (P.simpleDimensionMap hT hQ y) k :=
  le_antisymm (P.genericHom_le_old hT hQ x y) (P.old_genericHom_le hT hQ x y)

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
