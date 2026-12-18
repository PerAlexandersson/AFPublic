/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedHomInvariants
import Mathlib.Tactic

/-!
# Polynomial kernels of tensor-power maps

## Main declarations

* `tensorHomCoordinates_tprod_apply`
* `eval_mixedTensorPolynomial`
* `eval_homMixedPolynomial`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] (n p q : ℕ)

/-- Evaluate a coefficient tensor against one coordinate covector in each slot. -/
def tensorEvaluation (x : Fin p → Fin n → k) :
    (⨂[k] _ : Fin p, Fin n → k) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin p) k).compLinearMap
    (fun i ↦ dotProductBilin k k (x i)))

/-- Evaluation of a pure coefficient tensor is the product of its pairings. -/
@[simp] theorem tensorEvaluation_tprod (x v : Fin p → Fin n → k) :
    tensorEvaluation k n p x (PiTensorProduct.tprod k v) = ∏ i, dotProduct (x i) (v i) := by
  simp [tensorEvaluation, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply]

/-- The tensor-Hom dictionary applied to pure tensors gives the rank-one map. -/
theorem tensorHomCoordinates_tprod_apply (v : Fin p ⊕ Fin q → Fin n → k)
    (y : Fin q → Fin n → k) :
    tensorHomCoordinates k n (Fin p) (Fin q) (PiTensorProduct.tprod k v)
        (PiTensorProduct.tprod k y) =
      (∏ j, dotProduct (v (Sum.inr j)) (y j)) •
        PiTensorProduct.tprod k (fun i : Fin p ↦ v (Sum.inl i)) := by
  classical
  apply (tensorCoordinateBasis k n (Fin p)).repr.injective
  ext a
  have he := congrFun (LinearMap.toMatrix_mulVec_repr
    (tensorCoordinateBasis k n (Fin q)) (tensorCoordinateBasis k n (Fin p))
    (tensorHomCoordinates k n (Fin p) (Fin q) (PiTensorProduct.tprod k v))
    (PiTensorProduct.tprod k y)) a
  simp only [Matrix.mulVec, dotProduct] at he
  have hc (b : Fin q → Fin n) :
      (tensorCoordinateBasis k n (Fin p)).repr
        (tensorHomCoordinates k n (Fin p) (Fin q) (PiTensorProduct.tprod k v)
          (tensorCoordinateBasis k n (Fin q) b)) a =
        (∏ i : Fin p, v (Sum.inl i) (a i)) * ∏ j : Fin q, v (Sum.inr j) (b j) := by
    simpa only [LinearMap.toMatrix_apply] using
      tensorHomCoordinates_tprod_matrix k n (Fin p) (Fin q) v a b
  simp_rw [LinearMap.toMatrix_apply, hc] at he
  rw [← he]
  simp only [map_smul, Finsupp.smul_apply, tensorCoordinateBasis,
    Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- The polynomial interpretation is inverse to the tensor-Hom coefficient dictionary. -/
theorem homMixedPolynomial_tensorHomCoordinates
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    homMixedPolynomial k n p q (tensorHomCoordinates k n (Fin p) (Fin q) z) =
      (mixedTensorPolynomialEquiv k n p q z : MvPolynomial (MixedVar n p q) k) := by
  change (mixedTensorPolynomialEquiv k n p q
    ((tensorHomCoordinates k n (Fin p) (Fin q)).symm
      (tensorHomCoordinates k n (Fin p) (Fin q) z)) :
        MvPolynomial (MixedVar n p q) k) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Polynomial evaluation of a mixed coefficient tensor is tensor-Hom evaluation. -/
theorem eval_mixedTensorPolynomial (x : Fin p → Fin n → k) (y : Fin q → Fin n → k)
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    aeval (fun t : MixedVar n p q ↦ Sum.elim x y t.1 t.2)
        (mixedTensorPolynomialEquiv k n p q z : MvPolynomial (MixedVar n p q) k) =
      tensorEvaluation k n p x
        (tensorHomCoordinates k n (Fin p) (Fin q) z (PiTensorProduct.tprod k y)) := by
  induction z using PiTensorProduct.induction_on with
  | add z w hz hw =>
    simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hz, hw]
  | smul_tprod c v =>
    simp only [map_smul, Submodule.coe_smul, LinearMap.smul_apply]
    congr 1
    rw [mixedTensorPolynomialEquiv_tprod, tensorHomCoordinates_tprod_apply,
      map_smul, tensorEvaluation_tprod]
    simp only [map_prod, map_sum, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr, dotProduct, smul_eq_mul]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl (fun r _ ↦ mul_comm _ _)

/-- The actual mixed polynomial kernel of a map between tensor powers. -/
theorem eval_homMixedPolynomial
    (T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (x : Fin p → Fin n → k) (y : Fin q → Fin n → k) :
    aeval (fun t : MixedVar n p q ↦ Sum.elim x y t.1 t.2)
        (homMixedPolynomial k n p q T) =
      tensorEvaluation k n p x (T (PiTensorProduct.tprod k y)) := by
  obtain ⟨z, rfl⟩ := (tensorHomCoordinates k n (Fin p) (Fin q)).surjective T
  rw [homMixedPolynomial_tensorHomCoordinates, eval_mixedTensorPolynomial]

end Quiver.RepSpace.Spanning
