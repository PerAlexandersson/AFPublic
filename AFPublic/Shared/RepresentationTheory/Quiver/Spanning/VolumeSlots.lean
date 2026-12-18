/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VolumeEvaluation
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorEvaluation

/-!
# Explicit slot labels and evaluated iterated volumes

## Main declarations

* `repeatedVolumeInsertion_evaluation`
* `repeatedVolumeContraction_tprod`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct Nat

/-- The original slots inside the tensor degree obtained by iterated volume insertion. -/
def volumeHeadSlot (n q : ℕ) : (m : ℕ) → Fin q → Fin (volumeTensorDegree n q m)
  | 0 => id
  | m + 1 => fun i ↦ Fin.castAdd n (volumeHeadSlot n q m i)

/-- The ordered volume blocks, with their actual final tensor slot labels. -/
def volumeBlockSlots (n q : ℕ) : (m : ℕ) →
    List (Fin n → Fin (volumeTensorDegree n q m))
  | 0 => []
  | m + 1 =>
    (volumeBlockSlots n q m).map (fun b r ↦ Fin.castAdd n (b r)) ++
      [fun r ↦ Fin.natAdd (volumeTensorDegree n q m) r]

variable (k : Type*) [Field k] (n q : ℕ)

/-- Repeated volume insertion evaluates as pairings in the original slots times
one determinant for every explicitly labelled new block. -/
theorem repeatedVolumeInsertion_evaluation (m : ℕ)
    (x : Fin (volumeTensorDegree n q m) → Fin n → k)
    (z : ⨂[k] _ : Fin q, Fin n → k) :
    tensorEvaluation k n (volumeTensorDegree n q m) x (repeatedVolumeInsertion k n q m z) =
      tensorEvaluation k n q (fun i ↦ x (volumeHeadSlot n q m i)) z *
        ((volumeBlockSlots n q m).map (fun b ↦ Matrix.det (fun r ↦ x (b r)))).prod := by
  induction m with
  | zero =>
    dsimp only [volumeTensorDegree] at x ⊢
    change tensorEvaluation k n q x z = tensorEvaluation k n q x z * 1
    exact (mul_one _).symm
  | succ m hm =>
    dsimp only [volumeTensorDegree] at x ⊢
    change tensorEvaluation k n (volumeTensorDegree n q m + n) x
      (appendVolumeInsertion k n (volumeTensorDegree n q m)
        (repeatedVolumeInsertion k n q m z)) = _
    erw [tensorEvaluation_appendVolumeInsertion, hm]
    simp only [volumeHeadSlot, volumeBlockSlots]
    erw [List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton]
    simp only [Function.comp_def, mul_assoc]

/-- Repeated normalized contraction on a pure tensor: its remaining pure head,
the determinant of each contracted block, and the explicit factorial scalar. -/
theorem repeatedVolumeContraction_tprod (m : ℕ)
    (y : Fin (volumeTensorDegree n q m) → Fin n → k) :
    repeatedVolumeContraction k n q m (PiTensorProduct.tprod k y) =
      (((n ! : k)⁻¹) ^ m *
        ((volumeBlockSlots n q m).map (fun b ↦ Matrix.det (fun r ↦ y (b r)))).prod) •
          PiTensorProduct.tprod k (fun i ↦ y (volumeHeadSlot n q m i)) := by
  induction m with
  | zero =>
    dsimp only [volumeTensorDegree] at y ⊢
    change PiTensorProduct.tprod k y =
      (((n ! : k)⁻¹) ^ 0 * 1) • PiTensorProduct.tprod k y
    simp only [pow_zero, mul_one, one_smul]
  | succ m hm =>
    dsimp only [volumeTensorDegree] at y ⊢
    change repeatedVolumeContraction k n q m
      (appendVolumeContraction k n (volumeTensorDegree n q m) (PiTensorProduct.tprod k y)) = _
    erw [appendVolumeContraction_tprod, map_smul, hm]
    simp only [volumeHeadSlot, volumeBlockSlots]
    erw [List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton]
    simp only [Function.comp_def, smul_smul]
    congr 1
    rw [pow_succ]
    ring

end Quiver.RepSpace.Spanning
