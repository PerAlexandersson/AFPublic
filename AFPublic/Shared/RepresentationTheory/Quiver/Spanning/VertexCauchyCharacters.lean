/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.HomogeneousCauchyCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexTensorRegrouping
public import AFPublic.Shared.RepresentationTheory.GL.RationalContragredient
import Mathlib.Tactic

/-! # Vertex character spaces of the actual finite quiver Cauchy summands -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace Quiver.RepSpace.Spanning

open TauCeti
open scoped TensorProduct

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (d : ArrowIndex Q → ℕ) (p : ∀ e : ArrowIndex Q, (d e).Partition)

/-- The vertex belonging to each head or tail incidence of an actual arrow. -/
def arrowIncidenceVertex : ArrowIndex Q ⊕ ArrowIndex Q → Q
  | .inl e => e.2.1
  | .inr e => e.1

/-- The module on an actual incidence; heads carry dual modules. -/
abbrev arrowIncidenceModule : ArrowIndex Q ⊕ ArrowIndex Q → Type
  | .inl e => Module.Dual ℂ (weylModuleOfShape ℂ (a e.2.1)
      (YoungDiagram.ofPartition (p e))).toSubmodule
  | .inr e => (weylModuleOfShape ℂ (a e.1) (YoungDiagram.ofPartition (p e))).toSubmodule

/-- The canonical additive group on each actual incidence module. -/
instance arrowIncidenceAddCommGroup (s : ArrowIndex Q ⊕ ArrowIndex Q) :
    AddCommGroup (arrowIncidenceModule a d p s) := by
  cases s <;> dsimp only [arrowIncidenceModule] <;> infer_instance

/-- The canonical complex vector-space structure on each actual incidence module. -/
instance arrowIncidenceModuleComplex (s : ArrowIndex Q ⊕ ArrowIndex Q) :
    Module ℂ (arrowIncidenceModule a d p s) := by
  cases s <;> dsimp only [arrowIncidenceModule] <;> infer_instance

/-- The true local GL action on a labelled head or tail incidence. -/
def arrowIncidenceRep (s : ArrowIndex Q ⊕ ArrowIndex Q) :
    Representation ℂ (Matrix.GeneralLinearGroup (Fin (a (arrowIncidenceVertex s))) ℂ)
      (arrowIncidenceModule a d p s) := by
  cases s with
  | inl e =>
    dsimp only [arrowIncidenceVertex, arrowIncidenceModule, arrowIncidenceAddCommGroup,
      arrowIncidenceModuleComplex]
    exact (weylRepOfShape ℂ (a e.2.1) (YoungDiagram.ofPartition (p e))).dual
  | inr e =>
    dsimp only [arrowIncidenceVertex, arrowIncidenceModule, arrowIncidenceAddCommGroup,
      arrowIncidenceModuleComplex]
    exact weylRepOfShape ℂ (a e.1) (YoungDiagram.ofPartition (p e))

/-- The actual local tensor representation at each vertex. -/
abbrev cauchyVertexRep (q : Q) :=
  vertexFiberTensorRep (k := ℂ)
    (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
    arrowIncidenceVertex (arrowIncidenceRep a d p) q

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Replace all inverse-gauge arrow factors by their actual dual Weyl factors. -/
theorem arrowCauchyDualDecomposition :
    Nonempty ((arrowCauchyTensorRep a d p).Equiv
      (Representation.piTensorProduct fun e ↦
        (cauchyDualShapeRep (a e.2.1) (a e.1) (p e)).comp (arrowGaugeHom a e))) := by
  let E (e : ArrowIndex Q) :=
    (nonempty_equiv_cauchyShape_inverseGauge (a e.2.1) (a e.1) (p e)).some
  exact ⟨Representation.Equiv.piTensorEquiv fun e ↦
    .mk (E e).toLinearEquiv (fun U ↦ (E e).isIntertwining' (arrowGaugeHom a e U))⟩

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The genuine dual Cauchy tensors are the tensor of their labelled incidences. -/
theorem arrowDualCauchyIncidenceDecomposition [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Nonempty ((Representation.piTensorProduct fun e ↦
      (cauchyDualShapeRep (a e.2.1) (a e.1) (p e)).comp (arrowGaugeHom a e)).Equiv
      (incidenceTensorRep (k := ℂ)
      (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
      (M := arrowIncidenceModule a d p) arrowIncidenceVertex (arrowIncidenceRep a d p))) := by
  let ρ (e : ArrowIndex Q) : Representation ℂ
      (∀ q, Matrix.GeneralLinearGroup (Fin (a q)) ℂ) (arrowIncidenceModule a d p (.inl e)) :=
    ((weylRepOfShape ℂ (a e.2.1) (YoungDiagram.ofPartition (p e))).dual).comp
      (coordinateGroupHom (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ) e.2.1)
  let σ (e : ArrowIndex Q) : Representation ℂ
      (∀ q, Matrix.GeneralLinearGroup (Fin (a q)) ℂ) (arrowIncidenceModule a d p (.inr e)) :=
    (weylRepOfShape ℂ (a e.1) (YoungDiagram.ofPartition (p e))).comp
      (coordinateGroupHom (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ) e.1)
  let E := Representation.binaryTensorFlattenRepresentationEquiv
    (L := arrowIncidenceModule a d p) ρ σ
  refine ⟨.mk E.toLinearEquiv (fun U ↦ ?_)⟩
  have hs : (Representation.piTensorProduct fun e ↦
      (cauchyDualShapeRep (a e.2.1) (a e.1) (p e)).comp (arrowGaugeHom a e)) U =
      (Representation.piTensorProduct fun e ↦ (ρ e).tprod (σ e)) U := by
    simp only [Representation.piTensorProduct_apply]
    congr 1
    funext e
    simp only [cauchyDualShapeRep, MonoidHom.comp_apply,
      Representation.externalTensor_apply, Representation.tprod_apply]
    rfl
  have ht : incidenceTensorRep (k := ℂ)
      (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
      (M := arrowIncidenceModule a d p) arrowIncidenceVertex (arrowIncidenceRep a d p) =
      Representation.piTensorProduct (Sum.rec ρ σ) := by
    unfold incidenceTensorRep
    apply congrArg (fun r : ∀ s, Representation ℂ
      (∀ q, Matrix.GeneralLinearGroup (Fin (a q)) ℂ) (arrowIncidenceModule a d p s) ↦
        Representation.piTensorProduct r)
    funext s
    cases s <;> rfl
  rw [hs, ht]
  exact E.isIntertwining' U

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- An entire Cauchy summand decomposes into the independent representations at its vertices. -/
theorem arrowCauchyVertexDecomposition [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Nonempty ((arrowCauchyTensorRep a d p).Equiv
      (independentTensorRep (cauchyVertexRep a d p))) := by
  obtain ⟨E⟩ := arrowCauchyDualDecomposition a d p
  obtain ⟨F⟩ := arrowDualCauchyIncidenceDecomposition a d p
  exact ⟨(E.trans F).trans
    (vertexRegroupRepresentationEquiv
      (G := fun q ↦ Matrix.GeneralLinearGroup (Fin (a q)) ℂ)
      arrowIncidenceVertex (arrowIncidenceRep a d p))⟩

/-- The full character space of a Cauchy summand is the tensor of its vertex character spaces. -/
def arrowCauchyVertexCharacterEquiv (theta : Q → ℤ) :
    Representation.linearCharacterSpace (arrowCauchyTensorRep a d p)
      (matrixWeightCharacter a theta) ≃ₗ[ℂ]
      ⨂[ℂ] q, Representation.linearCharacterSpace (cauchyVertexRep a d p q)
        ((Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin (a q)) ℂ →* ℂˣ) ^
          theta q) := by
  let E := (arrowCauchyVertexDecomposition a d p).some
  exact (E.linearCharacterSpaceEquiv (matrixWeightCharacter a theta)).trans
    (independentCharacterTensorEquiv (cauchyVertexRep a d p)
      (fun q ↦ (Matrix.GeneralLinearGroup.det :
        Matrix.GeneralLinearGroup (Fin (a q)) ℂ →* ℂˣ) ^ theta q)).symm

end Quiver.RepSpace.Spanning
