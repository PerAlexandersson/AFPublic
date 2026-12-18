/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
import Mathlib.Tactic

/-! # Finite tensor and character-space decompositions -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct DirectSum

namespace Representation

variable {k G I : Type*} [Field k] [Group G]

/-- Equivariant equivalences tensor factorwise. -/
def Equiv.piTensorEquiv {V W : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) : (piTensorProduct ρ).Equiv (piTensorProduct σ) :=
  .mk (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv) fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, piTensorProduct_apply_tprod,
      PiTensorProduct.congr_tprod]
    apply congrArg (PiTensorProduct.tprod k)
    funext i
    exact LinearMap.congr_fun ((e i).isIntertwining' g) (x i)

/-- The finite tensor of equivariant direct sums is the direct sum over shape assignments. -/
def piTensorDirectSumEquiv [Finite I] {J : I → Type*} {V : ∀ i, J i → Type*}
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
    (ρ : ∀ i j, Representation k G (V i j)) :
    (piTensorProduct (fun i ↦ directSum (ρ i))).Equiv
      (directSum fun p : ∀ i, J i ↦ piTensorProduct fun i ↦ ρ i (p i)) :=
  .mk PiTensorProduct.ofDirectSumEquiv fun g ↦ by
    apply PiTensorProduct.ext
    ext x : 1
    apply DFinsupp.ext
    intro p
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, piTensorProduct_apply_tprod,
      PiTensorProduct.ofDirectSumEquiv_tprod_apply, directSum_apply, DirectSum.lmap_apply]

/-- Finite direct sums decompose a character space without an exactness or reductivity premise. -/
def linearCharacterDirectSumEquiv [Fintype I] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (χ : G →* kˣ) :
    linearCharacterSpace (directSum ρ) χ ≃ₗ[k] ∀ i, linearCharacterSpace (ρ i) χ := by
  let E := DirectSum.linearEquivFunOnFintype k I V
  have he (g : G) (x : ⨁ i, V i) (i : I) : E (directSum ρ g x) i = ρ i g (E x i) := by
    simp [E, directSum_apply]
  exact
    { toFun x i := ⟨E x i, fun g ↦ by
        have hx := congrArg (fun y ↦ E y i) (x.property g)
        simpa only [he, map_smul, Pi.smul_apply] using hx⟩
      invFun x := ⟨E.symm (fun i ↦ (x i).val), fun g ↦ by
        apply E.injective
        funext i
        simp only [he, LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply]
        exact (x i).property g⟩
      map_add' x y := funext fun i ↦ Subtype.ext (by simp)
      map_smul' c x := funext fun i ↦ Subtype.ext (by simp)
      left_inv x := Subtype.ext (E.symm_apply_apply x)
      right_inv x := funext fun i ↦ Subtype.ext (congrFun (E.apply_symm_apply _) i) }

end Representation
