/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Field.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Evaluation of a separated determinant pairing -/

public section

namespace CechCube

/-- The factorwise pairing sends the sum of determinants to the determinant of the identity. -/
theorem eval_pairing {n : ℕ} {I F k R : Type*} [Fintype I] [Field k] [Field F]
    [Algebra k F] [CommRing R] [Algebra k R] (o : I) (h : I → Fin n → F)
    (e : Fin n → F →ₐ[k] R) (ℓ : Fin n → I → F →ₗ[k] k)
    (hz : ∀ i, ∑ a, ℓ i a = 0)
    (hd : ∀ i j, (∑ a, ℓ i a (h a j)) = if i = j then 1 else 0)
    (P : (Fin n → I) → R →+ k)
    (hp : ∀ x (u : Fin n → F), P x (∏ i, e i (u i)) = ∏ i, ℓ i (x i) (u i)) :
    (∑ x : Fin n → I,
      P x (Matrix.of fun (i j : Fin n) ↦ e i (h (x i) j) - e i (h o j)).det) = 1 := by
  let A (x : Fin n → I) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ e i (h (x i) j) - e i (h o j)
  let B : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ ∑ a, ℓ i a (h a j - h o j)
  have hB : B = 1 := by
    ext i j
    have hzero : ∑ a, ℓ i a (h o j) = 0 := by
      simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (hz i) (h o j)
    change (∑ a, ℓ i a (h a j - h o j)) = (1 : Matrix (Fin n) (Fin n) k) i j
    rw [Matrix.one_apply]
    simp only [map_sub, Finset.sum_sub_distrib, hzero, sub_zero, hd]
  have he (x : Fin n → I) : P x (A x).det = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ∏ i, ℓ i (x i) (h (x i) (σ i) - h o (σ i)) := by
    rw [← Matrix.det_transpose (A x), Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, map_zsmul]
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, ← map_sub]
    exact congrArg (fun z : k ↦ (Equiv.Perm.sign σ : ℤ) • z)
      (hp x (fun i ↦ h (x i) (σ i) - h o (σ i)))
  change (∑ x : Fin n → I, P x (A x).det) = 1
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i, B i (σ i) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.smul_sum]
      exact congrArg (fun z : k ↦ (Equiv.Perm.sign σ : ℤ) • z)
        (Fintype.prod_sum (fun i a ↦ ℓ i a (h a (σ i) - h o (σ i)))).symm
    _ = B.det := by
      rw [← Matrix.det_transpose B, Matrix.det_apply]
      simp only [Units.smul_def, Matrix.transpose_apply]
    _ = 1 := by rw [hB, Matrix.det_one]

end CechCube
