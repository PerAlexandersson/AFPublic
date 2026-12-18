/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.IndependentCharacters
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
import Mathlib.Tactic

/-! # Regrouping tensor incidences by their actual vertices -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k Q S : Type*} [Field k] {G : Q → Type*} [∀ q, Group (G q)]
variable {M : S → Type*} [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)]

/-- Identify a vertex gauge with the gauge at an incidence lying over that vertex. -/
def vertexFiberGaugeHom (v : S → Q) (q : Q) (s : {s : S // v s = q}) : G q →* G (v s.val) := by
  rcases s with ⟨s, hs⟩
  cases hs
  exact MonoidHom.id _

/-- The dependent gauge transport agrees with evaluation of one global gauge. -/
theorem vertexFiberGaugeHom_apply (v : S → Q) (q : Q) (s : {s : S // v s = q})
    (g : ∀ q, G q) : vertexFiberGaugeHom v q s (g q) = g (v s.val) := by
  rcases s with ⟨s, hs⟩
  cases hs
  rfl

/-- The representation on the tensor of all incidences at a single vertex. -/
abbrev vertexFiberTensorRep (v : S → Q) (ρ : ∀ s, Representation k (G (v s)) (M s)) (q : Q) :
    Representation k (G q) (⨂[k] s : {s : S // v s = q}, M s.val) :=
  Representation.piTensorProduct fun s ↦ (ρ s.val).comp (vertexFiberGaugeHom v q s)

/-- The original representation acts on every incidence by its own vertex gauge. -/
abbrev incidenceTensorRep (v : S → Q) (ρ : ∀ s, Representation k (G (v s)) (M s)) :
    Representation k (∀ q, G q) (⨂[k] s, M s) :=
  Representation.piTensorProduct fun s ↦ (ρ s).comp (coordinateGroupHom (v s))

/-- Regroup the actual incidence factors by their vertex fibres. -/
def vertexRegroupEquiv [Finite Q] (v : S → Q) :
    (⨂[k] s, M s) ≃ₗ[k] ⨂[k] q : Q, ⨂[k] s : {s : S // v s = q}, M s.val :=
  (PiTensorProduct.reindex k M (Equiv.sigmaFiberEquiv v).symm).trans
    (PiTensorProduct.sigmaEquiv (R := k) (M := fun q (s : {s : S // v s = q}) ↦ M s.val)).symm

/-- Regrouping pure tensors retains the exact incidence labels. -/
theorem vertexRegroupEquiv_tprod [Finite Q] (v : S → Q) (x : ∀ s, M s) :
    vertexRegroupEquiv (k := k) v (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun q ↦ PiTensorProduct.tprod k fun s : {s : S // v s = q} ↦
        x s.val := by
  simp only [vertexRegroupEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    Equiv.symm_symm]
  exact PiTensorProduct.sigmaEquiv_symm_tprod
    (R := k) (M := fun q (s : {s : S // v s = q}) ↦ M s.val)
    (fun s ↦ x s.2.val)

/-- Regrouping by vertices gives the actual independent vertex representation. -/
def vertexRegroupRepresentationEquiv [Finite Q] (v : S → Q)
    (ρ : ∀ s, Representation k (G (v s)) (M s)) :
    (incidenceTensorRep v ρ).Equiv (independentTensorRep (vertexFiberTensorRep v ρ)) :=
  .mk (vertexRegroupEquiv v) fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      incidenceTensorRep, Representation.piTensorProduct_apply_tprod,
      vertexRegroupEquiv_tprod, independentTensorRep, vertexFiberTensorRep,
      MonoidHom.comp_apply, coordinateGroupHom, MonoidHom.coe_mk, OneHom.coe_mk,
      vertexFiberGaugeHom_apply]

end Quiver.RepSpace.Spanning

open scoped TensorProduct

namespace Representation

variable {k H I : Type*} [Field k] [Group H] [Finite I]
variable {L : I ⊕ I → Type*} [∀ s, AddCommGroup (L s)] [∀ s, Module k (L s)]

/-- Flatten the two tensor factors at every edge into the two labelled incidences. -/
def binaryTensorFlattenEquiv :
    (⨂[k] i, L (.inl i) ⊗[k] L (.inr i)) ≃ₗ[k] ⨂[k] s, L s :=
  (PiTensorProduct.tensorDistribEquiv k (fun i ↦ L (.inl i)) (fun i ↦ L (.inr i))).trans
    (PiTensorProduct.tmulEquivDep k L)

/-- The incidence flattening formula on generating pure tensors. -/
theorem binaryTensorFlattenEquiv_tprod (x : ∀ i, L (.inl i)) (y : ∀ i, L (.inr i)) :
    binaryTensorFlattenEquiv (k := k) (PiTensorProduct.tprod k fun i ↦ x i ⊗ₜ[k] y i) =
      PiTensorProduct.tprod k (Sum.rec x y) := by
  simp only [binaryTensorFlattenEquiv, LinearEquiv.trans_apply,
    PiTensorProduct.tensorDistribEquiv_tprod, PiTensorProduct.tmulEquivDep_apply]

/-- Flattening is equivariant for the original simultaneous action on both incidences. -/
def binaryTensorFlattenRepresentationEquiv
    (ρ : ∀ i, Representation k H (L (.inl i)))
    (σ : ∀ i, Representation k H (L (.inr i))) :
    (piTensorProduct fun i ↦ (ρ i).tprod (σ i)).Equiv
      (piTensorProduct (Sum.rec ρ σ)) :=
  .mk binaryTensorFlattenEquiv fun g ↦ by
    apply PiTensorProduct.ext_tprod_tmul
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, piTensorProduct_apply_tprod,
      tprod_apply, TensorProduct.map_tmul, binaryTensorFlattenEquiv_tprod]
    congr 1
    funext s
    cases s <;> rfl

end Representation
