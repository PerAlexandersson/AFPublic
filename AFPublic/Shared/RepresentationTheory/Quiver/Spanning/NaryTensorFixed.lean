/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorFixed
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Independent fixed spaces for a finite tensor family

## Main declarations

* `piTensor_independentFixed_eq_range`
* `piTensor_independentFixed_eq_span`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k I : Type*} [Field k] [DecidableEq I]
variable {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- An endomorphism acting on a single tensor factor. -/
def tensorAxisMap (i : I) (f : M i →ₗ[k] M i) :
    (⨂[k] j, M j) →ₗ[k] ⨂[k] j, M j :=
  PiTensorProduct.map (Function.update (fun j ↦ (LinearMap.id : M j →ₗ[k] M j)) i f)

/-- Isolating one factor identifies an axis operator with the corresponding binary operator. -/
theorem tensorAxisMap_isolate (i : I) (f : M i →ₗ[k] M i) (x : ⨂[k] j, M j) :
    PiTensorProduct.equivPiTensorComplSingletonTensor k M i (tensorAxisMap i f x) =
      TensorProduct.map LinearMap.id f
        (PiTensorProduct.equivPiTensorComplSingletonTensor k M i x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [tensorAxisMap, map_smul, PiTensorProduct.map_tprod,
      PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, TensorProduct.map_tmul,
      LinearMap.id_apply, Function.update_self]
    congr 2
    apply congrArg (PiTensorProduct.tprod k)
    funext j
    simp only [Function.update_of_ne j.property, LinearMap.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {G : I → Type*} (T : ∀ i, G i → M i →ₗ[k] M i)

/-- A fixed tensor is unchanged by any retraction onto the fixed subspace of one factor. -/
theorem tensorAxisMap_fixed_retraction (i : I)
    (r : M i →ₗ[k] operatorFixedSpace (T i))
    (hr : ∀ w : operatorFixedSpace (T i), r w = w)
    (x : ⨂[k] j, M j) (hx : ∀ g, tensorAxisMap i (T i g) x = x) :
    tensorAxisMap i ((operatorFixedSpace (T i)).subtype.comp r) x = x := by
  let E := PiTensorProduct.equivPiTensorComplSingletonTensor k M i
  have he : E x ∈ operatorFixedSpace
      (fun g ↦ TensorProduct.map (LinearMap.id :
        (⨂[k] j : ({i}ᶜ : Set I), M j) →ₗ[k] _) (T i g)) := by
    intro g
    rw [← tensorAxisMap_isolate, hx g]
  rw [tensor_rightFixed_eq_range (Module.Free.chooseBasis k
    (⨂[k] j : ({i}ᶜ : Set I), M j)) (T i)] at he
  obtain ⟨z, hz⟩ := he
  apply E.injective
  rw [tensorAxisMap_isolate, ← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, hr]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Fixed vectors for independent operators on a finite family are exactly tensors of local
fixed spaces. No group law, averaging operator or reductivity assumption is needed. -/
theorem piTensor_independentFixed_eq_range [Finite I] :
    (⨅ i, operatorFixedSpace (fun g ↦ tensorAxisMap i (T i g))) =
      LinearMap.range (PiTensorProduct.map (fun i ↦ (operatorFixedSpace (T i)).subtype)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let W (i : I) := operatorFixedSpace (T i)
  let r (i : I) : M i →ₗ[k] W i := (W i).subtype.leftInverse
  let P (i : I) : M i →ₗ[k] M i := (W i).subtype.comp (r i)
  have hr (i : I) (w : W i) : r i w = w :=
    LinearMap.leftInverse_apply_of_inj (W i).ker_subtype w
  ext x
  constructor
  · intro hx
    have hi (i : I) : tensorAxisMap i (P i) x = x :=
      tensorAxisMap_fixed_retraction T i (r i) (hr i) x
        ((Submodule.mem_iInf _).mp hx i)
    have hs (s : Finset I) : PiTensorProduct.map (fun i ↦
        if i ∈ s then P i else LinearMap.id) x = x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.notMem_empty, ite_false, PiTensorProduct.map_id,
          LinearMap.id_apply]
      | @insert i s his hs =>
        have hm : PiTensorProduct.map (fun j ↦
            if j ∈ insert i s then P j else LinearMap.id) =
            (tensorAxisMap i (P i)).comp
              (PiTensorProduct.map (fun j ↦ if j ∈ s then P j else LinearMap.id)) := by
          rw [tensorAxisMap, ← PiTensorProduct.map_comp]
          congr 1
          funext j
          by_cases hji : j = i
          · subst j
            simp [his]
          · simp [hji]
        rw [hm, LinearMap.comp_apply, hs, hi]
    refine ⟨PiTensorProduct.map r x, ?_⟩
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simpa only [Finset.mem_univ, ite_true] using hs Finset.univ
  · rintro ⟨z, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun i g ↦ ?_
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, PiTensorProduct.map_tprod, tensorAxisMap]
      congr 2
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self, Submodule.subtype_apply] using (v i).property g
      · simp [Function.update_of_ne hji]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Local spanning sets generate the simultaneous fixed space for any finite vertex set. -/
theorem piTensor_independentFixed_eq_span [Finite I] (S : ∀ i, Set (M i))
    (hT : ∀ i, operatorFixedSpace (T i) = Submodule.span k (S i)) :
    (⨅ i, operatorFixedSpace (fun g ↦ tensorAxisMap i (T i g))) =
      Submodule.span k {z | ∃ v : ∀ i, M i,
        (∀ i, v i ∈ S i) ∧ PiTensorProduct.tprod k v = z} := by
  classical
  let W (i : I) := operatorFixedSpace (T i)
  let g (i : I) (s : S i) : W i :=
    ⟨s.val, by
      change s.val ∈ operatorFixedSpace (T i)
      rw [hT i]
      exact Submodule.subset_span s.property⟩
  have hg (i : I) : Submodule.span k (Set.range (g i)) = ⊤ := by
    apply Submodule.map_injective_of_injective (W i).subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    change Submodule.span k (Set.range (fun s : S i ↦ s.val)) = W i
    have hs : Set.range (fun s : S i ↦ s.val) = S i := by ext x; simp
    rw [hs]
    exact (hT i).symm
  have ht := PiTensorProduct.submodule_span_eq_top (g := fun {i} ↦ g i) hg
  rw [piTensor_independentFixed_eq_range, ← Submodule.map_top, ← ht,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ (v i).val, fun i ↦ (v i).property, ?_⟩
    simp only [Function.comp_apply, PiTensorProduct.map_tprod, g, Submodule.subtype_apply]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i ↦ ⟨v i, hv i⟩, ?_⟩
    simp only [Function.comp_apply, PiTensorProduct.map_tprod, g, Submodule.subtype_apply]

end Quiver.RepSpace.Spanning
