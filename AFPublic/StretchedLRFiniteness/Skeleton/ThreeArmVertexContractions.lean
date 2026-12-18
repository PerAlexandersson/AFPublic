/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmIncidences
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmTensorCharacters
import AFPublic.Shared.RepresentationTheory.GL.SmallTensorCharacters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.IncidenceFiberEquivalences
import Mathlib.Tactic

/-! # The actual local factors in the three-arm finite character formula -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Spanning TauCeti
open scoped TensorProduct

/-- The two actual incidence factors at an interior vertex have the ordinary arm action. -/
theorem threeArm_interiorVertexEquiv {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) (hj : 0 < j.val) :
    Nonempty ((cauchyVertexRep a (threeArmArrowDegree a theta) p (.inl (h, j))).Equiv
      ((weylRepOfShape ℂ (a (.inl (h, j)))
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h (threeArmPredIndex j hj))))).dual.tprod
      (weylRepOfShape ℂ (a (.inl (h, j)))
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h j)))))) := by
  let d := threeArmArrowDegree a theta
  let q : ThreeArm W := .inl (h, j)
  let ρ (s : ThreeArmIncidenceFiber q) :
      Representation ℂ (Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
        (arrowIncidenceModule a d p s.val) :=
    (arrowIncidenceRep a d p s.val).comp
      (vertexFiberGaugeHom (G := fun v ↦ Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
        arrowIncidenceVertex q s)
  let e := threeArmInteriorIncidenceEquiv h j hj
  let E := Representation.piTensorReindexEquiv ρ e
  let M : PUnit.{1} ⊕ PUnit.{1} → Type := fun s ↦ match s with
    | .inl _ => Module.Dual ℂ (weylModuleOfShape ℂ (a q)
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h (threeArmPredIndex j hj))))).toSubmodule
    | .inr _ => (weylModuleOfShape ℂ (a q)
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h j)))).toSubmodule
  let _ (s) : AddCommGroup (M s) := by cases s <;> dsimp only [M] <;> infer_instance
  let _ (s) : Module ℂ (M s) := by cases s <;> dsimp only [M] <;> infer_instance
  let σ (s) : Representation ℂ (Matrix.GeneralLinearGroup (Fin (a q)) ℂ) (M s) := by
    cases s with
    | inl _ => exact (weylRepOfShape ℂ (a q)
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h (threeArmPredIndex j hj))))).dual
    | inr _ =>
      exact weylRepOfShape ℂ (a q) (YoungDiagram.ofPartition (p (threeArmArrowIndex h j)))
  let F (s) : (ρ (e.symm s)).Equiv (σ s) := by
    cases s with
    | inl u =>
      exact headIncidenceFiberEquiv a d p q
        (threeArmArrowIndex h (threeArmPredIndex j hj)) (threeArmPredIndex_head h j hj)
    | inr u => exact tailIncidenceFiberEquiv a d p q (threeArmArrowIndex h j) rfl
  exact ⟨(E.trans (Representation.Equiv.piTensorEquiv F)).trans
    (Representation.piTensorPairEquiv σ)⟩

/-- The only incidence at a leaf has its genuine outgoing Weyl representation. -/
theorem threeArm_leafVertexEquiv {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) (hj : j.val = 0) :
    Nonempty ((cauchyVertexRep a (threeArmArrowDegree a theta) p (.inl (h, j))).Equiv
      (weylRepOfShape ℂ (a (.inl (h, j)))
        (YoungDiagram.ofPartition (p (threeArmArrowIndex h j))))) := by
  let d := threeArmArrowDegree a theta
  let q : ThreeArm W := .inl (h, j)
  let ρ (s : ThreeArmIncidenceFiber q) :
      Representation ℂ (Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
        (arrowIncidenceModule a d p s.val) :=
    (arrowIncidenceRep a d p s.val).comp
      (vertexFiberGaugeHom (G := fun v ↦ Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
        arrowIncidenceVertex q s)
  let e := threeArmLeafIncidenceEquiv h j hj
  let E := Representation.piTensorReindexEquiv ρ e
  exact ⟨(E.trans (Representation.piTensorSubsingletonEquiv PUnit.unit
    (fun s ↦ ρ (e.symm s)))).trans
      (tailIncidenceFiberEquiv a d p q (threeArmArrowIndex h j) rfl)⟩

/-- The central incidence tensor is exactly the three terminal dual Weyl representations. -/
theorem threeArm_centerVertexEquiv {W : ℕ} (hW : 0 < W) (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) (p : ThreeArmCauchyAssignment a theta) :
    Nonempty ((cauchyVertexRep a (threeArmArrowDegree a theta) p (.inr ())).Equiv
      (((weylRepOfShape ℂ (a (.inr ()))
        (YoungDiagram.ofPartition (p (threeArmArrowIndex 0 (threeArmLastIndex hW))))).dual.tprod
        (weylRepOfShape ℂ (a (.inr ()))
          (YoungDiagram.ofPartition (p (threeArmArrowIndex 1 (threeArmLastIndex hW))))).dual).tprod
        (weylRepOfShape ℂ (a (.inr ()))
          (YoungDiagram.ofPartition (p (threeArmArrowIndex 2 (threeArmLastIndex hW))))).dual)) := by
  let d := threeArmArrowDegree a theta
  let q : ThreeArm W := .inr ()
  let ρ (s : ThreeArmIncidenceFiber q) :
      Representation ℂ (Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
        (arrowIncidenceModule a d p s.val) :=
    (arrowIncidenceRep a d p s.val).comp
      (vertexFiberGaugeHom (G := fun v ↦ Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
        arrowIncidenceVertex q s)
  let e := threeArmCenterIncidenceEquiv hW
  let E := Representation.piTensorReindexEquiv ρ e
  let σ (h : Fin 3) := (weylRepOfShape ℂ (a q)
    (YoungDiagram.ofPartition (p (threeArmArrowIndex h (threeArmLastIndex hW))))).dual
  let F (h : Fin 3) : (ρ (e.symm h)).Equiv (σ h) :=
    headIncidenceFiberEquiv a d p q (threeArmArrowIndex h (threeArmLastIndex hW))
      (threeArmLastIndex_head hW h)
  let H := Representation.piTensorReindexEquiv σ threeArmTensorTagEquiv
  exact ⟨((E.trans (Representation.Equiv.piTensorEquiv F)).trans H).trans
    (Representation.piTensorTripleEquiv (fun s ↦ σ (threeArmTensorTagEquiv.symm s)))⟩

end StretchedLRFiniteness.Skeleton
