/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.CharZero.Defs

/-! # Determinant tests for sums of alternating evaluations -/

public section

namespace AlternatingMap

/-- If the sum of all corresponding minors vanishes, then the sum of evaluations
of any alternating form on the row families vanishes. -/
theorem sum_eq_zero_of_det {K J ρ : Type} [Field K] [CharZero K] [Fintype J] [Finite ρ]
    {n : ℕ} (H : (ρ → K) [⋀^Fin n]→ₗ[K] K) (A : J → Fin n → ρ → K)
    (h : ∀ u : Fin n → ρ, ∑ j, (Matrix.of fun i l ↦ A j i (u l)).det = 0) :
    ∑ j, H (A j) = 0 := by
  classical
  let : Fintype ρ := Fintype.ofFinite ρ
  let B (u : Fin n → ρ) (i : Fin n) : ρ → K := Pi.single (u i) 1
  let p (M : Fin n → ρ → K) (u : Fin n → ρ) : K := ∏ i, M i (u i)
  have he (M : Fin n → ρ → K) : H M = ∑ u, p M u * H (B u) := by
    have hc : (fun i ↦ ∑ z : ρ, M i z • (Pi.single z 1 : ρ → K)) = M := by
      funext i z
      simp [Finset.sum_apply, Pi.single_apply]
    have hex := H.toMultilinearMap.map_sum (fun i z ↦ M i z • (Pi.single z 1 : ρ → K))
    simpa only [AlternatingMap.coe_multilinearMap, hc, p, B, MultilinearMap.map_smul_univ,
      RingHom.id_apply, smul_eq_mul] using hex
  have hperm (M : Fin n → ρ → K) (σ : Equiv.Perm (Fin n)) :
      ∑ u : Fin n → ρ, (Equiv.Perm.sign σ • ∏ i, M (σ i) (u i)) * H (B u) = H M := by
    let e := σ.symm.arrowCongr (Equiv.refl ρ)
    rw [← Equiv.sum_comp e (fun u ↦ (Equiv.Perm.sign σ • ∏ i, M (σ i) (u i)) * H (B u)),
      he M]
    apply Finset.sum_congr rfl
    intro u _
    change (Equiv.Perm.sign σ • ∏ i, M (σ i) (u (σ i))) * H (B u ∘ σ) = p M u * H (B u)
    rw [Equiv.prod_comp σ (fun i ↦ M i (u i)), smul_mul_assoc, ← mul_smul_comm]
    exact congrArg (p M u * ·) (H.map_congr_perm (B u) σ).symm
  let D (M : Fin n → ρ → K) (u : Fin n → ρ) := (Matrix.of fun i l ↦ M i (u l)).det
  let m := Fintype.card (Equiv.Perm (Fin n))
  have hw (M : Fin n → ρ → K) : ∑ u, D M u * H (B u) = (m : K) * H M := by
    simp only [D, Matrix.det_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hperm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
  have hzero : (m : K) * ∑ j, H (A j) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← hw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hh (u) : ∑ j, D (A j) u = 0 := h u
    simp only [hh, zero_mul, Finset.sum_const_zero]
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end AlternatingMap
