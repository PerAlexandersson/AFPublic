/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic

/-!
# Independent fixed spaces in a tensor product

## Main declarations

* `tensor_leftFixed_eq_range`, `tensor_rightFixed_eq_range`: expand in a basis of the
  unaffected factor to detect the fixed coefficients.
* `tensor_independentFixed_eq_range`: simultaneous fixed vectors are exactly the image
  of the tensor product of the two fixed spaces.
* `tensor_productFixed_eq_span`: explicit products of local generators span product invariants.

This is the factor-by-factor fixed-space argument in worksheet A3 and SVdB
arXiv:math/9907174v1, Section 2, before Theorem 2.1. No reductivity or FFT is assumed.
The operators may be any indexed linear families; no group-law hypothesis is needed.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k G H M N : Type*} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The subspace fixed by every operator in an indexed family. -/
def operatorFixedSpace (T : G → M →ₗ[k] M) : Submodule k M where
  carrier := {x | ∀ g, T g x = x}
  zero_mem' := by simp
  add_mem' hx hy g := by simp only [map_add, hx g, hy g]
  smul_mem' c x hx g := by simp only [map_smul, hx g]

/-- Basis coefficients commute with an operator acting on the first tensor factor. -/
theorem tensor_rightCoordinates_map {B : Type*} [DecidableEq B] (b : Module.Basis B k N)
    (T : M →ₗ[k] M) (x : M ⊗[k] N) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map T LinearMap.id x) =
      Finsupp.mapRange.linearMap T (TensorProduct.equivFinsuppOfBasisRight b x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    ext i
    simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Basis coefficients commute with an operator acting on the second tensor factor. -/
theorem tensor_leftCoordinates_map {B : Type*} [DecidableEq B] (b : Module.Basis B k M)
    (S : N →ₗ[k] N) (x : M ⊗[k] N) :
    TensorProduct.equivFinsuppOfBasisLeft b (TensorProduct.map LinearMap.id S x) =
      Finsupp.mapRange.linearMap S (TensorProduct.equivFinsuppOfBasisLeft b x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    ext i
    simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Fixed vectors for the first factor are the image of its fixed space tensored with
an arbitrary second factor. -/
theorem tensor_leftFixed_eq_range {B : Type*} (b : Module.Basis B k N)
    (T : G → M →ₗ[k] M) :
    operatorFixedSpace (fun g ↦ TensorProduct.map (T g) (LinearMap.id : N →ₗ[k] N)) =
      LinearMap.range (TensorProduct.map (operatorFixedSpace T).subtype
        (LinearMap.id : N →ₗ[k] N)) := by
  classical
  ext x
  constructor
  · intro hx
    let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
    let c := e x
    have hc (i : B) : c i ∈ operatorFixedSpace T := by
      intro g
      have he := tensor_rightCoordinates_map b (T g) x
      rw [hx g] at he
      exact (congrArg (fun f : B →₀ M ↦ f i) he).symm
    refine ⟨∑ i ∈ c.support, (⟨c i, hc i⟩ : operatorFixedSpace T) ⊗ₜ[k] b i, ?_⟩
    simp only [map_sum, TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
    simpa only [e, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] using
      e.symm_apply_apply x
  · rintro ⟨y, rfl⟩ g
    induction y using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, m.property g]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The symmetric statement for the second factor. -/
theorem tensor_rightFixed_eq_range {B : Type*} (b : Module.Basis B k M)
    (S : H → N →ₗ[k] N) :
    operatorFixedSpace (fun h ↦ TensorProduct.map (LinearMap.id : M →ₗ[k] M) (S h)) =
      LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[k] M)
        (operatorFixedSpace S).subtype) := by
  classical
  ext x
  constructor
  · intro hx
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := N) b
    let c := e x
    have hc (i : B) : c i ∈ operatorFixedSpace S := by
      intro h
      have he := tensor_leftCoordinates_map b (S h) x
      rw [hx h] at he
      exact (congrArg (fun f : B →₀ N ↦ f i) he).symm
    refine ⟨∑ i ∈ c.support, b i ⊗ₜ[k] (⟨c i, hc i⟩ : operatorFixedSpace S), ?_⟩
    simp only [map_sum, TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
    simpa only [e, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum] using
      e.symm_apply_apply x
  · rintro ⟨y, rfl⟩ h
    induction y using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, n.property h]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Taking independent fixed spaces commutes with tensor products over a field.
Iterating this equality is the product-of-vertex-groups step in the mixed-tensor argument. -/
theorem tensor_independentFixed_eq_range (T : G → M →ₗ[k] M) (S : H → N →ₗ[k] N) :
    operatorFixedSpace (fun g ↦ TensorProduct.map (T g) (LinearMap.id : N →ₗ[k] N)) ⊓
      operatorFixedSpace (fun h ↦ TensorProduct.map (LinearMap.id : M →ₗ[k] M) (S h)) =
      LinearMap.range (TensorProduct.map (operatorFixedSpace T).subtype
        (operatorFixedSpace S).subtype) := by
  classical
  let E := operatorFixedSpace T
  let F := operatorFixedSpace S
  let L : E ⊗[k] N →ₗ[k] M ⊗[k] N := TensorProduct.map E.subtype LinearMap.id
  have hL : Function.Injective L :=
    TensorProduct.map_injective_of_flat_flat E.subtype (LinearMap.id : N →ₗ[k] N)
      E.subtype_injective Function.injective_id
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    rw [tensor_leftFixed_eq_range (Module.Free.chooseBasis k N) T] at hx
    obtain ⟨y, hy⟩ := hx
    have hfy : y ∈ operatorFixedSpace
        (fun h ↦ TensorProduct.map (LinearMap.id : E →ₗ[k] E) (S h)) := by
      intro h
      apply hL
      have hc : L (TensorProduct.map LinearMap.id (S h) y) =
          TensorProduct.map LinearMap.id (S h) (L y) := by
        clear hy
        induction y using TensorProduct.inductionOn with
        | tmul m n => simp [L]
        | add y z hy hz => simp only [map_add, hy, hz]
      rw [hc, hy]
      exact hx' h
    rw [tensor_rightFixed_eq_range (Module.Free.chooseBasis k E) S] at hfy
    obtain ⟨z, hz⟩ := hfy
    refine ⟨z, ?_⟩
    have hc : TensorProduct.map E.subtype F.subtype z =
        L (TensorProduct.map LinearMap.id F.subtype z) := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul m n => simp [L]
      | add y z hy hz => simp only [map_add, hy, hz]
    rw [hc, hz]
    exact hy
  · rintro ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      constructor <;> intro g
      · simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
          m.property g]
      · simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
          n.property g]
    | add y z hy hz =>
      constructor <;> intro g
      · simp only [map_add, hy.1 g, hz.1 g]
      · simp only [map_add, hy.2 g, hz.2 g]

/-- For monoid representations, fixed vectors for the product action are the image
of the tensor product of the fixed spaces. This can be iterated over the vertices. -/
theorem tensor_productFixed_eq_range [Monoid G] [Monoid H]
    (T : G →* Module.End k M) (S : H →* Module.End k N) :
    operatorFixedSpace (fun gh : G × H ↦ TensorProduct.map (T gh.1) (S gh.2)) =
      LinearMap.range (TensorProduct.map (operatorFixedSpace (fun g ↦ T g)).subtype
        (operatorFixedSpace (fun h ↦ S h)).subtype) := by
  have he : operatorFixedSpace (fun gh : G × H ↦ TensorProduct.map (T gh.1) (S gh.2)) =
      operatorFixedSpace (fun g ↦ TensorProduct.map (T g) (LinearMap.id : N →ₗ[k] N)) ⊓
        operatorFixedSpace (fun h ↦ TensorProduct.map (LinearMap.id : M →ₗ[k] M) (S h)) := by
    ext x
    constructor
    · intro hx
      refine ⟨fun g ↦ ?_, fun h ↦ ?_⟩
      · simpa only [map_one, Module.End.one_eq_id] using hx (g, 1)
      · simpa only [map_one, Module.End.one_eq_id] using hx (1, h)
    · rintro ⟨hL, hR⟩ gh
      have hm : TensorProduct.map (T gh.1) (S gh.2) =
          (TensorProduct.map (T gh.1) (LinearMap.id : N →ₗ[k] N)).comp
            (TensorProduct.map (LinearMap.id : M →ₗ[k] M) (S gh.2)) := by
        ext m n
        simp
      change TensorProduct.map (T gh.1) (S gh.2) x = x
      rw [hm, LinearMap.comp_apply, hR gh.2, hL gh.1]
  exact he.trans (tensor_independentFixed_eq_range (fun g ↦ T g) (fun h ↦ S h))

/-- The product-action version with explicit local generators. -/
theorem tensor_productFixed_eq_span [Monoid G] [Monoid H]
    (T : G →* Module.End k M) (S : H →* Module.End k N)
    (s : Set M) (t : Set N) (hT : operatorFixedSpace (fun g ↦ T g) = Submodule.span k s)
    (hS : operatorFixedSpace (fun h ↦ S h) = Submodule.span k t) :
    operatorFixedSpace (fun gh : G × H ↦ TensorProduct.map (T gh.1) (S gh.2)) =
      Submodule.span k (Set.image2 (fun m n ↦ m ⊗ₜ[k] n) s t) := by
  rw [tensor_productFixed_eq_range, TensorProduct.range_map,
    Submodule.range_subtype, Submodule.range_subtype, hT, hS, Submodule.map₂_span_span]
  rfl

end Quiver.RepSpace.Spanning
