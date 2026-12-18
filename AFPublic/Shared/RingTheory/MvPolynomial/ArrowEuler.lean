/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Euler operators with nonnegative integral weights

For graph charts the arrow entries have weight one and the moving
graph coordinates have weight zero. We allow any natural weights here.
-/

public section

namespace MvPolynomial

variable {k σ : Type} [Field k] [Fintype σ]

/-- The weighted Euler operator on a polynomial ring. -/
@[expose] noncomputable def arrowEuler (w : σ → ℕ) :
    MvPolynomial σ k →ₗ[k] MvPolynomial σ k where
  toFun f := ∑ i, w i • (X i * pderiv i f)
  map_add' f g := by simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Derivation.map_smul, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem arrowEuler_apply (w : σ → ℕ) (f : MvPolynomial σ k) :
    arrowEuler w f = ∑ i, w i • (X i * pderiv i f) := rfl

theorem arrowEuler_X (w : σ → ℕ) (i : σ) :
    arrowEuler w (X i : MvPolynomial σ k) = w i • X i := by
  rw [arrowEuler_apply, Finset.sum_eq_single i]
  · rw [pderiv_X_self, mul_one]
  · intro j _ hj
    rw [pderiv_X_of_ne (Ne.symm hj), mul_zero, smul_zero]
  · simp

theorem arrowEuler_mul (w : σ → ℕ) (f g : MvPolynomial σ k) :
    arrowEuler w (f * g) = arrowEuler w f * g + f * arrowEuler w g := by
  simp only [arrowEuler_apply, pderiv_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [nsmul_eq_mul]
  ring

theorem pderiv_arrowEuler (w : σ → ℕ) (j : σ) (f : MvPolynomial σ k) :
    pderiv j (arrowEuler w f) = arrowEuler w (pderiv j f) + w j • pderiv j f := by
  simp only [arrowEuler_apply, map_sum, map_nsmul, pderiv_mul, smul_add,
    Finset.sum_add_distrib, pderiv_comm j _ f]
  rw [add_comm _ (w j • pderiv j f), Finset.sum_eq_single j]
  · rw [pderiv_X_self, one_mul]
  · intro i _ hi
    rw [pderiv_X_of_ne hi, zero_mul, smul_zero]
  · simp

theorem arrowEuler_span (w : σ → ℕ) (f : MvPolynomial σ k) :
    f ∈ Submodule.span k {v | ∃ n : ℕ, arrowEuler w v = n • v} := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | monomial m a =>
    apply Submodule.subset_span
    refine ⟨∑ i, w i * m i, ?_⟩
    simp only [arrowEuler_apply, X_mul_pderiv_monomial, smul_smul, Finset.sum_smul]

theorem arrowEuler_of_gradient {ι : Type} [Fintype ι] (w : σ → ℕ)
    (P : ι → MvPolynomial σ k) (hP : ∀ i, arrowEuler w (P i) = P i)
    (f : MvPolynomial σ k) (g : ι → MvPolynomial σ k)
    (hg : ∀ j, pderiv j f = ∑ i, g i * pderiv j (P i)) :
    arrowEuler w f = ∑ i, g i * P i := by
  conv_rhs => enter [2, i, 2]; rw [← hP i]
  simp only [arrowEuler_apply, hg, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nsmul_eq_mul]
  ring

end MvPolynomial
