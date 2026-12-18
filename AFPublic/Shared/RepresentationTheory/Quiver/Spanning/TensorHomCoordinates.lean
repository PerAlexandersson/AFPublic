/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearCoordinates
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Coefficient tensors as maps between tensor powers

## Main declarations

* `tensorHomCoordinates`: the explicit basis coefficient dictionary.
* `tensorHomCoordinates_tprod_matrix`: its outer-product formula.
* `tensorCoordinateTranspose_map`: transposition in every factor.
* `tensorHomCoordinates_map_factors`: the left/right action law.

The linear identification keeps its basis transpose explicit. Covectors are not
silently identified with vectors as representations.

Worksheet A3 in issue144-7594089647.md and issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable (k : Type*) [Field k] (n : ℕ) (I J : Type*) [Fintype I] [Fintype J]

open Classical in
/-- The standard basis of a coordinate tensor power, indexed by entry assignments. -/
def tensorCoordinateBasis : Module.Basis (I → Fin n) k (⨂[k] _ : I, Fin n → k) :=
  Basis.piTensorProduct (fun _ : I ↦ Pi.basisFun k (Fin n))

open Classical in
/-- Splitting an assignment on a sum of slot types turns its coefficient function into a matrix. -/
def assignmentMatrixEquiv : ((I ⊕ J → Fin n) → k) ≃ₗ[k]
    Matrix (I → Fin n) (J → Fin n) k where
  toFun c a b := c (Sum.elim a b)
  invFun M a := M (fun i ↦ a (Sum.inl i)) (fun j ↦ a (Sum.inr j))
  left_inv c := by
    funext a
    change c (Sum.elim (fun i ↦ a (Sum.inl i)) (fun j ↦ a (Sum.inr j))) = c a
    apply congrArg c
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
/-- Coordinate tensors with two slot types, regarded as maps between tensor powers.
The basis identification here is purely linear; its action law must be transported explicitly. -/
def tensorHomCoordinates : (⨂[k] _ : I ⊕ J, Fin n → k) ≃ₗ[k]
    ((⨂[k] _ : J, Fin n → k) →ₗ[k] ⨂[k] _ : I, Fin n → k) :=
  ((tensorCoordinateBasis k n (I ⊕ J)).equivFun.trans
    (assignmentMatrixEquiv k n I J)).trans
      (LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)).symm

open Classical in
/-- Matrix coefficients of the dictionary are the actual mixed tensor coefficients. -/
theorem tensorHomCoordinates_matrix (z : ⨂[k] _ : I ⊕ J, Fin n → k)
    (a : I → Fin n) (b : J → Fin n) :
    LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)
        (tensorHomCoordinates k n I J z) a b =
      (tensorCoordinateBasis k n (I ⊕ J)).repr z (Sum.elim a b) := by
  change (LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I))
    ((LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)).symm
      (assignmentMatrixEquiv k n I J ((tensorCoordinateBasis k n (I ⊕ J)).equivFun z))) a b = _
  rw [LinearEquiv.apply_symm_apply]
  change (tensorCoordinateBasis k n (I ⊕ J)).equivFun z (Sum.elim a b) = _
  rw [Module.Basis.equivFun_apply]

open Classical in
/-- A pure mixed tensor has the outer-product coefficient matrix. -/
theorem tensorHomCoordinates_tprod_matrix (v : I ⊕ J → Fin n → k)
    (a : I → Fin n) (b : J → Fin n) :
    LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)
        (tensorHomCoordinates k n I J (PiTensorProduct.tprod k v)) a b =
      (∏ i : I, v (Sum.inl i) (a i)) * ∏ j : J, v (Sum.inr j) (b j) := by
  rw [tensorHomCoordinates_matrix]
  simp only [tensorCoordinateBasis, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

open Classical in
/-- The coefficient matrix of an independent tensor-factor map. -/
theorem tensorCoordinateBasis_map_matrix
    (f : I → (Fin n → k) →ₗ[k] Fin n → k) (a b : I → Fin n) :
    LinearMap.toMatrix (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I)
        (PiTensorProduct.map f) a b = ∏ i : I, f i (Pi.basisFun k (Fin n) (b i)) (a i) := by
  simp only [LinearMap.toMatrix_apply, tensorCoordinateBasis, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]

open Classical in
/-- The basis transpose, with the chosen coefficient bases made explicit. -/
def tensorCoordinateTranspose
    (F : Module.End k (⨂[k] _ : I, Fin n → k)) :
    Module.End k (⨂[k] _ : I, Fin n → k) :=
  (LinearMap.toMatrix (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I)).symm
    (LinearMap.toMatrix (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I) F).transpose

open Classical in
/-- Transposition of tensor-factor maps is transposition in every factor. -/
theorem tensorCoordinateTranspose_map
    (f : I → (Fin n → k) →ₗ[k] Fin n → k) :
    tensorCoordinateTranspose k n I (PiTensorProduct.map f) =
      PiTensorProduct.map (fun i ↦ Matrix.toLin' (LinearMap.toMatrix' (f i)).transpose) := by
  apply (LinearMap.toMatrix (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I)).injective
  ext a b
  simp only [tensorCoordinateTranspose, LinearEquiv.apply_symm_apply, Matrix.transpose_apply,
    tensorCoordinateBasis_map_matrix]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Pi.basisFun_apply, LinearMap.toMatrix'_apply, Matrix.toLin'_apply]

open Classical in
private theorem tensor_map_tprod_coefficient
    (f : I → (Fin n → k) →ₗ[k] Fin n → k) (v : I → Fin n → k) (a : I → Fin n) :
    (∏ i : I, f i (v i) (a i)) =
      ∑ b : I → Fin n, (∏ i : I, f i (Pi.basisFun k (Fin n) (b i)) (a i)) *
        ∏ i : I, v i (b i) := by
  have he := congrFun (LinearMap.toMatrix_mulVec_repr
    (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I)
    (PiTensorProduct.map f) (PiTensorProduct.tprod k v)) a
  simp only [Matrix.mulVec, dotProduct] at he
  simp_rw [tensorCoordinateBasis_map_matrix] at he
  simpa only [PiTensorProduct.map_tprod, tensorCoordinateBasis,
    Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr] using he.symm

open Classical in
/-- Independent actions on the two slot types act by left and transposed right
matrix multiplication in the explicit tensor-Hom dictionary. -/
theorem tensorHomCoordinates_map_matrix
    (f : I → (Fin n → k) →ₗ[k] Fin n → k)
    (g : J → (Fin n → k) →ₗ[k] Fin n → k)
    (z : ⨂[k] _ : I ⊕ J, Fin n → k) :
    LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)
        (tensorHomCoordinates k n I J (PiTensorProduct.map (Sum.elim f g) z)) =
      LinearMap.toMatrix (tensorCoordinateBasis k n I) (tensorCoordinateBasis k n I)
          (PiTensorProduct.map f) *
        LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)
          (tensorHomCoordinates k n I J z) *
        (LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n J)
          (PiTensorProduct.map g)).transpose := by
  induction z using PiTensorProduct.induction_on with
  | add z w hz hw =>
    simp only [map_add, hz, hw, Matrix.mul_add, Matrix.add_mul]
  | smul_tprod c v =>
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext a b
    simp only [PiTensorProduct.map_tprod, tensorHomCoordinates_tprod_matrix,
      Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply, Matrix.transpose_apply,
      tensorCoordinateBasis_map_matrix]
    rw [tensor_map_tprod_coefficient k n I f (fun i ↦ v (Sum.inl i)) a,
      tensor_map_tprod_coefficient k n J g (fun j ↦ v (Sum.inr j)) b]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring

open Classical in
/-- The tensor-Hom action law, retaining the chosen-basis transpose explicitly. -/
theorem tensorHomCoordinates_map
    (f : I → (Fin n → k) →ₗ[k] Fin n → k)
    (g : J → (Fin n → k) →ₗ[k] Fin n → k)
    (z : ⨂[k] _ : I ⊕ J, Fin n → k) :
    tensorHomCoordinates k n I J (PiTensorProduct.map (Sum.elim f g) z) =
      (PiTensorProduct.map f).comp ((tensorHomCoordinates k n I J z).comp
        (tensorCoordinateTranspose k n J (PiTensorProduct.map g))) := by
  apply (LinearMap.toMatrix (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)).injective
  rw [tensorHomCoordinates_map_matrix,
    LinearMap.toMatrix_comp (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n I)
      (tensorCoordinateBasis k n I),
    LinearMap.toMatrix_comp (tensorCoordinateBasis k n J) (tensorCoordinateBasis k n J)
      (tensorCoordinateBasis k n I)]
  simp only [tensorCoordinateTranspose, LinearEquiv.apply_symm_apply, Matrix.mul_assoc]

open Classical in
/-- In particular, the contravariant block contributes its transpose before
precomposition; vectors and covectors are not identified as representations. -/
theorem tensorHomCoordinates_map_factors
    (f : I → (Fin n → k) →ₗ[k] Fin n → k)
    (g : J → (Fin n → k) →ₗ[k] Fin n → k)
    (z : ⨂[k] _ : I ⊕ J, Fin n → k) :
    tensorHomCoordinates k n I J (PiTensorProduct.map (Sum.elim f g) z) =
      (PiTensorProduct.map f).comp ((tensorHomCoordinates k n I J z).comp
        (PiTensorProduct.map (fun j ↦ Matrix.toLin' (LinearMap.toMatrix' (g j)).transpose))) := by
  rw [tensorHomCoordinates_map, tensorCoordinateTranspose_map]

end Quiver.RepSpace.Spanning
