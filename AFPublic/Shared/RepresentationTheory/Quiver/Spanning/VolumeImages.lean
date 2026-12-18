/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VolumeSlots
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VolumeEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedFFTVolumeReduction
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The explicit pairing and bracket products of volume-orbit maps

## Main declarations

* `volumeInsertion_image_mem`
* `volumeContraction_image_mem`
* `mixedTensorFFTInput`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct Nat

variable (k : Type*) [Field k] (n p q : ℕ)

/-- Evaluation of one frozen pairing. -/
theorem eval_mixedPairing (x : Fin p → Fin n → k) (y : Fin q → Fin n → k)
    (v : Fin p) (c : Fin q) :
    aeval (fun t : MixedVar n p q ↦ Sum.elim x y t.1 t.2) (mixedPairing (k := k) v c) =
      dotProduct (x v) (y c) := by
  simp only [mixedPairing, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, dotProduct]

/-- Evaluation of a vector bracket, in its actual frozen column convention. -/
theorem eval_mixedVectorDet (x : Fin p → Fin n → k) (y : Fin q → Fin n → k)
    (v : Fin n → Fin p) :
    aeval (fun t : MixedVar n p q ↦ Sum.elim x y t.1 t.2) (mixedVectorDet (k := k) v) =
      Matrix.det (fun r ↦ x (v r)) := by
  let E : MvPolynomial (MixedVar n p q) k →ₐ[k] k :=
    aeval (fun t ↦ Sum.elim x y t.1 t.2)
  have he := E.map_det (fun r c : Fin n ↦ (X (Sum.inl (v c), r) :
    MvPolynomial (MixedVar n p q) k))
  change E (Matrix.det (fun r c : Fin n ↦
    (X (Sum.inl (v c), r) : MvPolynomial (MixedVar n p q) k))) =
      Matrix.det (fun r c : Fin n ↦ E (X (Sum.inl (v c), r))) at he
  calc
    _ = Matrix.det (fun r c : Fin n ↦ x (v c) r) := by
      simpa only [mixedVectorDet, E, aeval_X, Sum.elim_inl] using he
    _ = _ := Matrix.det_transpose (fun r ↦ x (v r))

/-- Evaluation of a covector bracket, with its frozen row convention. -/
theorem eval_mixedCovectorDet (x : Fin p → Fin n → k) (y : Fin q → Fin n → k)
    (v : Fin n → Fin q) :
    aeval (fun t : MixedVar n p q ↦ Sum.elim x y t.1 t.2) (mixedCovectorDet (k := k) v) =
      Matrix.det (fun r ↦ y (v r)) := by
  let E : MvPolynomial (MixedVar n p q) k →ₐ[k] k :=
    aeval (fun t ↦ Sum.elim x y t.1 t.2)
  have he := E.map_det (fun r c : Fin n ↦ (X (Sum.inr (v r), c) :
    MvPolynomial (MixedVar n p q) k))
  change E (Matrix.det (fun r c : Fin n ↦
    (X (Sum.inr (v r), c) : MvPolynomial (MixedVar n p q) k))) =
      Matrix.det (fun r c : Fin n ↦ E (X (Sum.inr (v r), c))) at he
  simpa only [mixedCovectorDet, E, aeval_X, Sum.elim_inr] using he

/-- The actual pairing/vector-bracket product of a permuted volume insertion. -/
def volumeInsertionContraction (n q m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n q m))) :
    MixedContraction n (volumeTensorDegree n q m) q where
  pairings := List.ofFn (fun j : Fin q ↦ (σ (volumeHeadSlot n q m j), j))
  vectors := (volumeBlockSlots n q m).map (fun b r ↦ σ (b r))
  covectors := []

/-- The actual pairing/covector-bracket product of a permuted normalized contraction. -/
def volumeContractionContraction (n p m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n p m))) :
    MixedContraction n p (volumeTensorDegree n p m) where
  pairings := List.ofFn (fun j : Fin p ↦ (j, σ.symm (volumeHeadSlot n p m j)))
  vectors := []
  covectors := (volumeBlockSlots n p m).map (fun b r ↦ σ.symm (b r))

/-- The explicit insertion product has precisely the evaluated tensor kernel. -/
theorem eval_volumeInsertionContraction (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n q m)))
    (x : Fin (volumeTensorDegree n q m) → Fin n → k) (y : Fin q → Fin n → k) :
    aeval (fun t : MixedVar n (volumeTensorDegree n q m) q ↦ Sum.elim x y t.1 t.2)
        (mixedContractionPolynomial (k := k) (volumeInsertionContraction n q m σ)) =
      (∏ j, dotProduct (x (σ (volumeHeadSlot n q m j))) (y j)) *
        ((volumeBlockSlots n q m).map (fun b ↦ Matrix.det (fun r ↦ x (σ (b r))))).prod := by
  simp only [mixedContractionPolynomial, volumeInsertionContraction, map_mul,
    map_list_prod, map_prod, List.map_map, List.map_ofFn, List.prod_ofFn, List.map_nil,
    List.prod_nil, mul_one, Function.comp_def, eval_mixedPairing, eval_mixedVectorDet]

/-- The explicit contraction product evaluates with the inverse slot permutation. -/
theorem eval_volumeContractionContraction (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n p m)))
    (x : Fin p → Fin n → k) (y : Fin (volumeTensorDegree n p m) → Fin n → k) :
    aeval (fun t : MixedVar n p (volumeTensorDegree n p m) ↦ Sum.elim x y t.1 t.2)
        (mixedContractionPolynomial (k := k) (volumeContractionContraction n p m σ)) =
      (∏ j, dotProduct (x j) (y (σ.symm (volumeHeadSlot n p m j)))) *
        ((volumeBlockSlots n p m).map (fun b ↦ Matrix.det (fun r ↦ y (σ.symm (b r))))).prod := by
  simp only [mixedContractionPolynomial, volumeContractionContraction, map_mul,
    map_list_prod, map_prod, List.map_map, List.map_ofFn, List.prod_ofFn, List.map_nil,
    List.prod_nil, mul_one, Function.comp_def, eval_mixedPairing, eval_mixedCovectorDet]

variable [Infinite k]

/-- The polynomial image of a permuted insertion is the literal contraction product. -/
theorem volumeInsertion_image_eq (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n q m))) :
    homMixedPolynomial k n (volumeTensorDegree n q m) q
        ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m)) =
      mixedContractionPolynomial (k := k) (volumeInsertionContraction n q m σ) := by
  refine MvPolynomial.funext fun w ↦ ?_
  let x : Fin (volumeTensorDegree n q m) → Fin n → k := fun i r ↦ w (Sum.inl i, r)
  let y : Fin q → Fin n → k := fun j r ↦ w (Sum.inr j, r)
  have hw : (fun t : MixedVar n (volumeTensorDegree n q m) q ↦
      Sum.elim x y t.1 t.2) = w := by
    funext t
    rcases t with ⟨i, r⟩
    cases i <;> rfl
  have he : aeval (fun t : MixedVar n (volumeTensorDegree n q m) q ↦ Sum.elim x y t.1 t.2)
      (homMixedPolynomial k n (volumeTensorDegree n q m) q
        ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m))) =
      aeval (fun t : MixedVar n (volumeTensorDegree n q m) q ↦ Sum.elim x y t.1 t.2)
        (mixedContractionPolynomial (k := k) (volumeInsertionContraction n q m σ)) := by
    rw [eval_homMixedPolynomial, LinearMap.comp_apply, tensorEvaluation_perm,
      repeatedVolumeInsertion_evaluation, tensorEvaluation_tprod, eval_volumeInsertionContraction]
  simpa only [aeval_eq_eval, hw] using he

/-- The polynomial image of a normalized contraction has only its explicit factorial scalar. -/
theorem volumeContraction_image_eq (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n p m))) :
    homMixedPolynomial k n p (volumeTensorDegree n p m)
        ((repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ)) =
      C (((n ! : k)⁻¹) ^ m) *
        mixedContractionPolynomial (k := k) (volumeContractionContraction n p m σ) := by
  refine MvPolynomial.funext fun w ↦ ?_
  let x : Fin p → Fin n → k := fun i r ↦ w (Sum.inl i, r)
  let y : Fin (volumeTensorDegree n p m) → Fin n → k := fun j r ↦ w (Sum.inr j, r)
  have hw : (fun t : MixedVar n p (volumeTensorDegree n p m) ↦
      Sum.elim x y t.1 t.2) = w := by
    funext t
    rcases t with ⟨i, r⟩
    cases i <;> rfl
  have he : aeval (fun t : MixedVar n p (volumeTensorDegree n p m) ↦ Sum.elim x y t.1 t.2)
      (homMixedPolynomial k n p (volumeTensorDegree n p m)
        ((repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ))) =
      aeval (fun t : MixedVar n p (volumeTensorDegree n p m) ↦ Sum.elim x y t.1 t.2)
        (C (((n ! : k)⁻¹) ^ m) *
          mixedContractionPolynomial (volumeContractionContraction n p m σ)) := by
    rw [eval_homMixedPolynomial, LinearMap.comp_apply, TauCeti.permTensorAction_apply,
      LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, repeatedVolumeContraction_tprod,
      map_smul, tensorEvaluation_tprod, map_mul, aeval_C, eval_volumeContractionContraction]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    ring
  simpa only [aeval_eq_eval, hw] using he

omit [Infinite k] in
/-- Every tensor-power map has an actual multilinear mixed polynomial kernel. -/
theorem homMixedPolynomial_homogeneous
    (T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k) :
    (homMixedPolynomial k n p q T).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q)) :=
  ((mixedPolynomialHomEquiv k n p q).symm T).property

variable [CharZero k]

omit [CharZero k] in
/-- The positive volume-image membership required by the exact frozen FFT reduction. -/
theorem volumeInsertion_image_mem (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n q m))) :
    homMixedPolynomial k n (volumeTensorDegree n q m) q
        ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m)) ∈
      mixedContractionSpan (k := k) n (volumeTensorDegree n q m) q := by
  have hd := homMixedPolynomial_homogeneous k n (volumeTensorDegree n q m) q
    ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
      (repeatedVolumeInsertion k n q m))
  rw [volumeInsertion_image_eq] at hd ⊢
  exact Submodule.subset_span ⟨volumeInsertionContraction n q m σ, rfl, hd⟩

/-- The normalized negative volume-image membership required by the frozen FFT reduction. -/
theorem volumeContraction_image_mem (m : ℕ)
    (σ : Equiv.Perm (Fin (volumeTensorDegree n p m))) :
    homMixedPolynomial k n p (volumeTensorDegree n p m)
        ((repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ)) ∈
      mixedContractionSpan (k := k) n p (volumeTensorDegree n p m) := by
  let c : k := ((n ! : k)⁻¹) ^ m
  have hc : c ≠ 0 := pow_ne_zero m (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  let D := volumeContractionContraction n p m σ
  have hd := homMixedPolynomial_homogeneous k n p (volumeTensorDegree n p m)
    ((repeatedVolumeContraction k n p m).comp
      (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ))
  rw [volumeContraction_image_eq] at hd
  change C c * mixedContractionPolynomial (k := k) D ∈
    weightedHomogeneousSubmodule k mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin (volumeTensorDegree n p m))) at hd
  have hD : mixedContractionPolynomial (k := k) D ∈
      weightedHomogeneousSubmodule k mixedSlotWeight
        (squarefreeExponent (Fin p ⊕ Fin (volumeTensorDegree n p m))) := by
    have hs := (weightedHomogeneousSubmodule k mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin (volumeTensorDegree n p m)))).smul_mem c⁻¹ hd
    simpa only [smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      using hs
  rw [volumeContraction_image_eq]
  have hs : mixedContractionPolynomial (k := k) D ∈ mixedContractionSpan n p
      (volumeTensorDegree n p m) := Submodule.subset_span ⟨D, rfl, hD⟩
  simpa only [smul_eq_C_mul] using (mixedContractionSpan n p
    (volumeTensorDegree n p m)).smul_mem c hs

omit [Infinite k] in
/-- The exact frozen mixed-tensor FFT over an algebraically closed characteristic-zero field. -/
theorem mixedTensorFFTInput [IsAlgClosed k] : MixedTensorFFTInput k := by
  exact mixedTensorFFTInput_of_volume_images k
    (fun n _ q m σ ↦ volumeInsertion_image_mem k n q m σ)
    fun n _ p m σ ↦ volumeContraction_image_mem k n p m σ

end Quiver.RepSpace.Spanning
