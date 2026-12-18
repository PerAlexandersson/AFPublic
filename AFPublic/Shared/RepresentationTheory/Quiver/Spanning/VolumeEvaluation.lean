/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorEvaluation
import Mathlib.Tactic

/-!
# Evaluation of alternating volume insertions and contractions

## Main declarations

* `tensorEvaluation_perm`
* `tensorEvaluation_append`
* `tensorEvaluation_volume`
* `appendVolumeContraction_tprod`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct Nat

variable (k : Type*) [Field k] (n p q : ℕ)

/-- Permuting coefficient factors relabels the evaluation slots by the forward permutation. -/
theorem tensorEvaluation_perm (σ : Equiv.Perm (Fin p)) (x : Fin p → Fin n → k)
    (z : ⨂[k] _ : Fin p, Fin n → k) :
    tensorEvaluation k n p x (TauCeti.permTensorAction k n p σ z) =
      tensorEvaluation k n p (fun i ↦ x (σ i)) z := by
  induction z using PiTensorProduct.induction_on with
  | add z w hz hw => simp only [map_add, hz, hw]
  | smul_tprod c v =>
    simp only [map_smul, TauCeti.permTensorAction_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod, tensorEvaluation_tprod]
    congr 1
    calc
      _ = ∏ i, dotProduct (x (σ i)) (v (σ.symm (σ i))) :=
        (Equiv.prod_comp σ (fun i ↦ dotProduct (x i) (v (σ.symm i)))).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact congrArg (fun j ↦ dotProduct (x (σ i)) (v j)) (σ.symm_apply_apply i)

/-- Tensor concatenation splits the coordinate evaluation into two factors. -/
theorem tensorEvaluation_append (x : Fin (p + q) → Fin n → k)
    (a : ⨂[k] _ : Fin p, Fin n → k) (b : ⨂[k] _ : Fin q, Fin n → k) :
    tensorEvaluation k n (p + q) x (tensorPowerAppendEquiv k n p q (a ⊗ₜ[k] b)) =
      tensorEvaluation k n p (fun i ↦ x (Fin.castAdd q i)) a *
        tensorEvaluation k n q (fun j ↦ x (Fin.natAdd p j)) b := by
  induction a using PiTensorProduct.induction_on with
  | add a a' ha ha' =>
    simp only [TensorProduct.add_tmul, map_add, ha, ha', add_mul]
  | smul_tprod c v =>
    induction b using PiTensorProduct.induction_on with
    | add b b' hb hb' =>
      simp only [TensorProduct.tmul_add, map_add, hb, hb', mul_add]
    | smul_tprod d w =>
      have hp := (Equiv.prod_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q))
        (fun i ↦ dotProduct (x i) (Sum.elim v w (finSumFinEquiv.symm i)))).symm
      simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Sum.elim_inl, Sum.elim_inr] at hp
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
        tensorPowerAppendEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
        PiTensorProduct.reindex_tprod, tensorEvaluation_tprod, hp, smul_eq_mul]
      ring

/-- The alternating volume has the determinant as its coordinate evaluation. -/
theorem tensorEvaluation_volume (x : Fin n → Fin n → k) :
    tensorEvaluation k n n x (tensorVolume k n) = Matrix.det x := by
  have he := congrArg (fun A ↦ A (Pi.basisFun k (Fin n)))
    ((tensorEvaluation k n n x).compMultilinearMap_alternatization (PiTensorProduct.tprod k))
  calc
    _ = ((tensorEvaluation k n n x).compMultilinearMap
        (PiTensorProduct.tprod k)).alternatization (Pi.basisFun k (Fin n)) := by
      simpa only [LinearMap.compAlternatingMap_apply, tensorVolume] using he.symm
    _ = _ := by
      rw [MultilinearMap.alternatization_apply, ← Matrix.det_transpose x, Matrix.det_apply]
      simp only [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
        tensorEvaluation_tprod, Pi.basisFun_apply, dotProduct_single_one]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1

/-- The standard determinant covector contracts a pure tensor by its row determinant. -/
theorem tensorDeterminant_tprod_eq_det (v : Fin n → Fin n → k) :
    tensorDeterminant k n (PiTensorProduct.tprod k v) = Matrix.det v := by
  rw [tensorDeterminant_tprod, Pi.basisFun_det_apply]
  rfl

/-- The explicit inverse concatenation on pure tensors. -/
theorem tensorPowerAppendEquiv_symm_tprod (v : Fin (p + q) → Fin n → k) :
    (tensorPowerAppendEquiv k n p q).symm (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ v (Fin.castAdd q i)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j ↦ v (Fin.natAdd p j)) := by
  simp [tensorPowerAppendEquiv, LinearEquiv.trans_symm, PiTensorProduct.reindex_symm,
    PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_symm_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- A normalized appended determinant contracts the final pure block explicitly. -/
theorem appendVolumeContraction_tprod (v : Fin (p + n) → Fin n → k) :
    appendVolumeContraction k n p (PiTensorProduct.tprod k v) =
      ((n ! : k)⁻¹ * Matrix.det (fun j ↦ v (Fin.natAdd p j))) •
        PiTensorProduct.tprod k (fun i ↦ v (Fin.castAdd n i)) := by
  simp only [appendVolumeContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorPowerAppendEquiv_symm_tprod, TensorProduct.map_tmul, LinearMap.id_apply,
    normalizedTensorDeterminant, LinearMap.smul_apply, tensorDeterminant_tprod_eq_det,
    TensorProduct.rid_tmul, smul_eq_mul]

/-- Appending a volume multiplies the evaluation by the determinant of its new slots. -/
theorem tensorEvaluation_appendVolumeInsertion (x : Fin (p + n) → Fin n → k)
    (z : ⨂[k] _ : Fin p, Fin n → k) :
    tensorEvaluation k n (p + n) x (appendVolumeInsertion k n p z) =
      tensorEvaluation k n p (fun i ↦ x (Fin.castAdd n i)) z *
        Matrix.det (fun j ↦ x (Fin.natAdd p j)) := by
  simp only [appendVolumeInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, TensorProduct.mk_apply, tensorEvaluation_append, tensorEvaluation_volume]

end Quiver.RepSpace.Spanning
