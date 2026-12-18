/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.GL.CentralCharacterHom
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import Mathlib.Tactic

/-! # Equivariant indexed tensors with one, two, or three factors -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace Representation

variable {k G I J : Type*} [Field k] [Group G]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Relabelling the exact finite incidence set intertwines its indexed tensor action. -/
def piTensorReindexEquiv (ρ : ∀ i, Representation k G (V i)) (e : I ≃ J) :
    (piTensorProduct ρ).Equiv (piTensorProduct fun j ↦ ρ (e.symm j)) :=
  .mk (PiTensorProduct.reindex k V e) fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      piTensorProduct_apply_tprod, PiTensorProduct.reindex_tprod]

/-- A tensor with one actual incidence is the representation on that incidence. -/
def piTensorSubsingletonEquiv [Subsingleton I] (i : I) (ρ : ∀ i, Representation k G (V i)) :
    (piTensorProduct ρ).Equiv (ρ i) :=
  .mk (PiTensorProduct.subsingletonEquiv i) fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      piTensorProduct_apply_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]

variable {L : I ⊕ J → Type*} [∀ s, AddCommGroup (L s)] [∀ s, Module k (L s)]

/-- Separate two disjoint sets of labelled tensor incidences equivariantly. -/
def piTensorSumEquiv (ρ : ∀ s, Representation k G (L s)) :
    (piTensorProduct ρ).Equiv
      ((piTensorProduct fun i ↦ ρ (.inl i)).tprod (piTensorProduct fun j ↦ ρ (.inr j))) :=
  .mk (PiTensorProduct.tmulEquivDep k L).symm fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      piTensorProduct_apply_tprod, PiTensorProduct.tmulEquivDep_symm_apply,
      tprod_apply, TensorProduct.map_tmul]

/-- Two labelled singleton incidences have the ordinary binary tensor action. -/
def piTensorPairEquiv {M : PUnit.{1} ⊕ PUnit.{1} → Type*} [∀ s, AddCommGroup (M s)]
    [∀ s, Module k (M s)] (ρ : ∀ s, Representation k G (M s)) :
    (piTensorProduct ρ).Equiv ((ρ (.inl PUnit.unit)).tprod (ρ (.inr PUnit.unit))) :=
  (piTensorSumEquiv ρ).trans
    ((piTensorSubsingletonEquiv PUnit.unit (fun i ↦ ρ (.inl i))).tensorEquiv
      (piTensorSubsingletonEquiv PUnit.unit (fun j ↦ ρ (.inr j))))

/-- Three singleton incidences have the associated three-fold tensor action. -/
def piTensorTripleEquiv {M : (PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1} → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)]
    (ρ : ∀ s, Representation k G (M s)) :
    (piTensorProduct ρ).Equiv
      (((ρ (.inl (.inl PUnit.unit))).tprod (ρ (.inl (.inr PUnit.unit)))).tprod
        (ρ (.inr PUnit.unit))) :=
  (piTensorSumEquiv ρ).trans
    ((piTensorPairEquiv (fun i ↦ ρ (.inl i))).tensorEquiv
      (piTensorSubsingletonEquiv PUnit.unit (fun j ↦ ρ (.inr j))))

end Representation
