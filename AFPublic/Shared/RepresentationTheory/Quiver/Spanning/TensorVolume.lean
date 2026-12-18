/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Alternating volume tensors and normalized determinant contraction

## Main declarations

* `tensorDeterminant_volume`: determinant contraction of the volume tensor is `n!`.
* `map_tensorVolume`, `tensorDeterminant_comp_map`: the determinant character laws.
* `normalizedTensorDeterminant_volume`: the explicit characteristic-zero splitting.

This is the single-volume block in issue144-7594089647.md, worksheet A3.
Reference: SVdB arXiv:math/9907174v1, Section 2; multilinear alternatization.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct Nat

variable (k : Type*) [Field k] (n : ℕ)

/-- The unnormalized alternating tensor of the standard basis. -/
def tensorVolume : ⨂[k] _ : Fin n, Fin n → k :=
  (PiTensorProduct.tprod k).alternatization (Pi.basisFun k (Fin n))

/-- Contraction of a tensor by the standard determinant form. -/
def tensorDeterminant : (⨂[k] _ : Fin n, Fin n → k) →ₗ[k] k :=
  PiTensorProduct.lift (Pi.basisFun k (Fin n)).det.toMultilinearMap

/-- The determinant contraction on a pure tensor. -/
@[simp] theorem tensorDeterminant_tprod (v : Fin n → Fin n → k) :
    tensorDeterminant k n (PiTensorProduct.tprod k v) =
      (Pi.basisFun k (Fin n)).det v := by
  simp only [tensorDeterminant, PiTensorProduct.lift.tprod,
    AlternatingMap.coe_multilinearMap]

/-- Alternatizing the determinant multiplies it by the number of permutations. -/
theorem tensorDeterminant_volume : tensorDeterminant k n (tensorVolume k n) = (n ! : k) := by
  have hc : (tensorDeterminant k n).compMultilinearMap (PiTensorProduct.tprod k) =
      (Pi.basisFun k (Fin n)).det.toMultilinearMap := by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, tensorDeterminant_tprod,
      AlternatingMap.coe_multilinearMap]
  have he := (tensorDeterminant k n).compMultilinearMap_alternatization
    (PiTensorProduct.tprod k)
  rw [hc, AlternatingMap.coe_alternatization] at he
  have hv := congrArg (fun A ↦ A (Pi.basisFun k (Fin n))) he
  simpa only [smul_apply, Fintype.card_fin, Module.Basis.det_self,
    nsmul_eq_mul, mul_one, LinearMap.compAlternatingMap_apply, tensorVolume] using hv.symm

/-- Applying the same endomorphism to a volume tensor multiplies it by the determinant. -/
theorem map_tensorVolume (f : (Fin n → k) →ₗ[k] Fin n → k) :
    PiTensorProduct.map (fun _ : Fin n ↦ f) (tensorVolume k n) =
      LinearMap.det f • tensorVolume k n := by
  let A := (PiTensorProduct.tprod k (s := fun _ : Fin n ↦ Fin n → k)).alternatization
  have hc : (PiTensorProduct.map (fun _ : Fin n ↦ f)).compAlternatingMap A =
      A.compLinearMap f := by
    rw [← LinearMap.compMultilinearMap_alternatization,
      ← MultilinearMap.alternatization_compLinearMap]
    congr 1
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
      MultilinearMap.compLinearMap_apply]
  have hd := AlternatingMap.compLinearMap_eq_det_smul (Pi.basisFun k (Fin n)) A f
  simpa only [LinearMap.compAlternatingMap_apply, smul_apply,
    A, tensorVolume] using congrArg (fun B ↦ B (Pi.basisFun k (Fin n))) (hc.trans hd)

/-- The determinant covector has the same transformation law under precomposition. -/
theorem tensorDeterminant_comp_map (f : (Fin n → k) →ₗ[k] Fin n → k) :
    (tensorDeterminant k n).comp (PiTensorProduct.map (fun _ : Fin n ↦ f)) =
      LinearMap.det f • tensorDeterminant k n := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simpa only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, tensorDeterminant_tprod, LinearMap.smul_apply,
    Function.comp_def, smul_eq_mul] using (Pi.basisFun k (Fin n)).det_comp f v

/-- The normalized determinant covector, dividing by the single-block factorial. -/
def normalizedTensorDeterminant : (⨂[k] _ : Fin n, Fin n → k) →ₗ[k] k :=
  (n ! : k)⁻¹ • tensorDeterminant k n

/-- The scalar used in the volume splitting is explicitly invertible in characteristic zero. -/
@[simp] theorem normalizedTensorDeterminant_volume [CharZero k] :
    normalizedTensorDeterminant k n (tensorVolume k n) = 1 := by
  have hn : (n ! : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [normalizedTensorDeterminant, LinearMap.smul_apply, tensorDeterminant_volume,
    smul_eq_mul, inv_mul_cancel₀ hn]

/-- The normalized contraction also carries the determinant character. -/
theorem normalizedTensorDeterminant_comp_map (f : (Fin n → k) →ₗ[k] Fin n → k) :
    (normalizedTensorDeterminant k n).comp (PiTensorProduct.map (fun _ : Fin n ↦ f)) =
      LinearMap.det f • normalizedTensorDeterminant k n := by
  simp only [normalizedTensorDeterminant, LinearMap.smul_comp,
    tensorDeterminant_comp_map, smul_smul, mul_comm]

end Quiver.RepSpace.Spanning
