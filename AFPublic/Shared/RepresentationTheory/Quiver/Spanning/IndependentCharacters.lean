/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.NaryTensorFixed
public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorFixed

/-! # Independent vertex character spaces -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k I : Type*} [Field k] {G : I → Type*} [∀ i, Group (G i)]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Evaluation at one component of a dependent product of groups. -/
def coordinateGroupHom (i : I) : (∀ j, G j) →* G i where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every vertex group acts on its own tensor factor. -/
abbrev independentTensorRep (ρ : ∀ i, Representation k (G i) (V i)) :
    Representation k (∀ i, G i) (⨂[k] i, V i) :=
  Representation.piTensorProduct fun i ↦ (ρ i).comp (coordinateGroupHom i)

/-- Independent fixed vectors are exactly the range of the tensor of local fixed spaces. -/
theorem independentTensorFixed_eq_range [Finite I] (ρ : ∀ i, Representation k (G i) (V i)) :
    operatorFixedSpace (independentTensorRep ρ) =
      LinearMap.range (PiTensorProduct.map fun i ↦ (operatorFixedSpace (ρ i)).subtype) := by
  classical
  rw [← piTensor_independentFixed_eq_range (fun i g ↦ ρ i g)]
  ext z
  constructor
  · intro hz
    refine (Submodule.mem_iInf _).mpr fun i g ↦ ?_
    have he := hz (Function.update (1 : ∀ j, G j) i g)
    have hf : (fun j ↦ ρ j ((Function.update (1 : ∀ j, G j) i g) j)) =
        Function.update (fun j ↦ (LinearMap.id : V j →ₗ[k] V j)) i (ρ i g) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj, Module.End.one_eq_id]
    simp only [independentTensorRep, Representation.piTensorProduct_apply,
      MonoidHom.comp_apply, coordinateGroupHom, MonoidHom.coe_mk, OneHom.coe_mk] at he
    rwa [hf] at he
  · intro hz g
    rw [piTensor_independentFixed_eq_range (fun i g ↦ ρ i g)] at hz
    obtain ⟨x, rfl⟩ := hz
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, PiTensorProduct.map_tprod,
        independentTensorRep, Representation.piTensorProduct_apply_tprod, MonoidHom.comp_apply,
        coordinateGroupHom, MonoidHom.coe_mk, OneHom.coe_mk, Submodule.subtype_apply]
      congr 2
      funext i
      exact (x i).property (g i)
    | add x y hx hy => simp only [map_add, hx, hy]

variable [Fintype I]

/-- The product of the independent vertex characters. -/
def independentTensorCharacter (χ : ∀ i, G i →* kˣ) : (∀ i, G i) →* kˣ where
  toFun g := ∏ i, χ i (g i)
  map_one' := by simp
  map_mul' g h := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- Twisting each independent factor twists the tensor by the product character. -/
theorem independentTensorRep_charTwist (ρ : ∀ i, Representation k (G i) (V i))
    (χ : ∀ i, G i →* kˣ) (g : ∀ i, G i) (z : ⨂[k] i, V i) :
    independentTensorRep (fun i ↦ Representation.charTwist (χ i)⁻¹ (ρ i)) g z =
      ((independentTensorCharacter χ g : kˣ) : k)⁻¹ • independentTensorRep ρ g z := by
  have he : independentTensorRep (fun i ↦ Representation.charTwist (χ i)⁻¹ (ρ i)) g =
      ((independentTensorCharacter χ g : kˣ) : k)⁻¹ • independentTensorRep ρ g := by
    apply PiTensorProduct.ext
    ext x : 1
    simp only [LinearMap.compMultilinearMap_apply, independentTensorRep,
      Representation.piTensorProduct_apply_tprod, MonoidHom.comp_apply,
      coordinateGroupHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Representation.charTwist_apply_apply, LinearMap.smul_apply]
    rw [(PiTensorProduct.tprod k).map_smul_univ]
    congr 1
    simp only [independentTensorCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Units.coe_prod,
      RingHom.id_apply, Finset.prod_inv_distrib]
  exact LinearMap.congr_fun he z

/-- Character spaces for independent vertex actions are exactly tensors of the
local character spaces. No averaging or reductivity assumption is needed. -/
theorem independentTensorCharacter_eq_range (ρ : ∀ i, Representation k (G i) (V i))
    (χ : ∀ i, G i →* kˣ) :
    Representation.linearCharacterSpace (independentTensorRep ρ) (independentTensorCharacter χ) =
      LinearMap.range (PiTensorProduct.map fun i ↦
        (Representation.linearCharacterSpace (ρ i) (χ i)).subtype) := by
  classical
  have hl (i : I) : operatorFixedSpace (Representation.charTwist (χ i)⁻¹ (ρ i)) =
      Representation.linearCharacterSpace (ρ i) (χ i) := by
    ext v
    change (∀ g, Representation.charTwist (χ i)⁻¹ (ρ i) g v = v) ↔ _
    refine forall_congr' fun g ↦ ?_
    simp only [Representation.charTwist_apply_apply, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val]
    exact inv_smul_eq_iff₀ (Units.ne_zero (χ i g))
  have hg : operatorFixedSpace
      (independentTensorRep fun i ↦ Representation.charTwist (χ i)⁻¹ (ρ i)) =
      Representation.linearCharacterSpace (independentTensorRep ρ)
        (independentTensorCharacter χ) := by
    ext z
    change (∀ g, independentTensorRep _ g z = z) ↔ _
    refine forall_congr' fun g ↦ ?_
    rw [independentTensorRep_charTwist]
    exact inv_smul_eq_iff₀ (Units.ne_zero (independentTensorCharacter χ g))
  rw [← hg, independentTensorFixed_eq_range]
  exact congrArg (fun A : ∀ i, Submodule k (V i) ↦
    LinearMap.range (PiTensorProduct.map fun i ↦ (A i).subtype)) (funext hl)

/-- The tensor product of local character spaces is linearly equivalent to the
complete product-character space, through its actual subtype tensor map. -/
def independentCharacterTensorEquiv (ρ : ∀ i, Representation k (G i) (V i))
    (χ : ∀ i, G i →* kˣ) :
    (⨂[k] i, Representation.linearCharacterSpace (ρ i) (χ i)) ≃ₗ[k]
      Representation.linearCharacterSpace (independentTensorRep ρ)
        (independentTensorCharacter χ) := by
  let C (i : I) := Representation.linearCharacterSpace (ρ i) (χ i)
  let r (i : I) : V i →ₗ[k] C i := (C i).subtype.leftInverse
  let F := PiTensorProduct.map fun i ↦ (C i).subtype
  have hr (i : I) : (r i).comp (C i).subtype = LinearMap.id :=
    LinearMap.ext fun v ↦ LinearMap.leftInverse_apply_of_inj (C i).ker_subtype v
  have he : (PiTensorProduct.map r).comp F = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp_rw [hr]
    exact PiTensorProduct.map_id
  have hF : Function.Injective F :=
    Function.LeftInverse.injective (fun z ↦ LinearMap.congr_fun he z)
  exact (LinearEquiv.ofInjective F hF).trans
    (LinearEquiv.ofEq _ _ (independentTensorCharacter_eq_range ρ χ).symm)

/-- The dimension of a finite indexed tensor product is the product of dimensions. -/
theorem finrank_indexedTensor [∀ i, Module.Finite k (V i)] :
    Module.finrank k (⨂[k] i, V i) = ∏ i, Module.finrank k (V i) := by
  classical
  let b (i : I) := Module.finBasis k (V i)
  simpa only [Fintype.card_pi, Fintype.card_fin] using
    Module.finrank_eq_card_basis (Basis.piTensorProduct b)

end Quiver.RepSpace.Spanning
