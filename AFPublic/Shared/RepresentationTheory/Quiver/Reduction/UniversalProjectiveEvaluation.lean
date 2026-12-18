/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGenerator

/-! # Actual evaluation coordinates for the fixed generator -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

namespace UniversalProjectiveExtension

variable {e : Q → ℕ} {E : CoordRep k Q e} {v : Q}
variable (T : UniversalProjectiveExtension E v) {b : Q → ℕ} (B : CoordRep k Q b)

/-- Restrict to the old projective, expressed without a representation equality cast. -/
def projectiveRestriction (f : homSpace T.total B) : homSpace (vertexProjective v) B :=
  ⟨fun i ↦ (f.val i).comp ((T.subobject.carrier i).subtype.comp (T.base i).symm.toLinearMap), by
    rw [mem_homSpace]
    refine fun i j c ↦ LinearMap.ext fun x ↦ ?_
    have hbase := congrArg (fun A ↦ A i j c x) T.base_eq
    change (T.base j) (T.subobject.restrict i j c ((T.base i).symm x)) =
      vertexProjective v i j c x at hbase
    have hh := LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c)
      ((T.base i).symm x)
    change B i j c (f.val i ((T.base i).symm x)) =
      f.val j ((T.base j).symm (vertexProjective v i j c x))
    rw [← hbase, (T.base j).symm_apply_apply]
    exact hh⟩

/-- Evaluate an actual extension morphism on the embedded old path generator. -/
def generatorEvaluation : homSpace T.total B →ₗ[k] (Fin (b v) → k) where
  toFun f := f.val v T.generatorVector
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem generatorEvaluation_injective
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    Function.Injective (T.generatorEvaluation B) := by
  intro f g hfg
  have hp : T.projectiveRestriction B f = T.projectiveRestriction B g :=
    (vertexProjectiveHomEquiv v B).injective hfg
  have hr : homRestrict T.subobject B f = homRestrict T.subobject B g := by
    refine Subtype.ext (funext fun i ↦ LinearMap.ext fun y ↦ ?_)
    change f.val i y = g.val i y
    have hh := congrArg (fun h ↦ h.val i (T.base i y)) hp
    simpa only [projectiveRestriction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply] using hh
  obtain ⟨hQH, hQE⟩ := T.quotient_perpendicular B hH hExt
  let _ := hQH
  let _ := hQE
  exact (homRestrict_bijective_of_perp T.subobject B).injective hr

/-- The actual old-generator evaluation is bijective on perpendicular targets. -/
def generatorEvaluationEquiv (hH : Subsingleton (homSpace E B))
    (hExt : Subsingleton (extSpace E B)) : homSpace T.total B ≃ₗ[k] (Fin (b v) → k) :=
  LinearEquiv.ofBijective (T.generatorEvaluation B)
    ⟨T.generatorEvaluation_injective B hH hExt,
      fun x ↦ T.exists_hom_generatorVector B hH hExt x⟩

end UniversalProjectiveExtension

variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- Actual vector coordinates on Hom from the fixed generator. -/
def generatorComponents [DecidableEq Q] {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    homSpace (fixedPerpendicularGenerator E T) B ≃ₗ[k] ∀ v, Fin (b v) → k := by
  let _ : Fintype Q := Fintype.ofFinite Q
  exact (homSpacePiSourceEquiv (fun v ↦ (T v).total) B).trans
    (LinearEquiv.piCongrRight fun v ↦ (T v).generatorEvaluationEquiv B hH hExt)

@[simp] theorem generatorComponents_apply [DecidableEq Q] {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
    (f : homSpace (fixedPerpendicularGenerator E T) B) (v : Q) :
    generatorComponents E T B hH hExt f v = f.val v (Pi.single v (T v).generatorVector) := rfl

/-- Opposite-endomorphism linearity implies the original scalar linearity. -/
def homModuleLinear {a b : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b)
    (F : homSpace (fixedPerpendicularGenerator E T) A
      →ₗ[(representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ]
      homSpace (fixedPerpendicularGenerator E T) B) :
    homSpace (fixedPerpendicularGenerator E T) A →ₗ[k]
      homSpace (fixedPerpendicularGenerator E T) B where
  toFun := F
  map_add' := F.map_add
  map_smul' c f := by
    rw [← representationEnd_algebraMap_smul (fixedPerpendicularGenerator E T) A,
      F.map_smul, representationEnd_algebraMap_smul]
    rfl

end Quiver.RepSpace.Reduction
