/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.ArrowEuler
public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Euler weights of gradient coefficients -/

public section

namespace MvPolynomial

open scoped Matrix

/-- In the gradient basis given by a map of Euler weight one, applying the Euler
operator to the gradient coefficients adds one to their weight. -/
theorem arrowEuler_gradient {k σ ι : Type} [Field k] [Fintype σ] [Fintype ι] [DecidableEq ι]
    (w : σ → ℕ) (P : ι → MvPolynomial σ k) (e : ι ≃ σ)
    (hJ : polynomialJacobianMinor P e ≠ 0) (hP : ∀ i, arrowEuler w (P i) = P i)
    (f : MvPolynomial σ k) (g : ι → MvPolynomial σ k)
    (hg : ∀ j, pderiv j f = ∑ i, g i * pderiv j (P i))
    (n : ℕ) (hn : arrowEuler w f = n • f) (i : ι) :
    arrowEuler w (g i) + g i = n • g i := by
  have hrow (j : σ) : ∑ i, (arrowEuler w (g i) + g i) * pderiv j (P i) =
      ∑ i, (n • g i) * pderiv j (P i) := by
    have hPi (i : ι) : arrowEuler w (pderiv j (P i)) + w j • pderiv j (P i) =
        pderiv j (P i) := by
      rw [← pderiv_arrowEuler, hP]
    calc
      _ = ∑ i, (arrowEuler w (g i * pderiv j (P i)) + w j • (g i * pderiv j (P i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [arrowEuler_mul, ← mul_smul_comm, add_mul, add_assoc, ← mul_add, hPi]
      _ = arrowEuler w (pderiv j f) + w j • pderiv j f := by
        rw [hg j, map_sum, Finset.smul_sum, Finset.sum_add_distrib]
      _ = n • pderiv j f := by rw [← pderiv_arrowEuler, hn, map_nsmul]
      _ = _ := by
        rw [hg j, Finset.smul_sum]
        simp only [smul_mul_assoc]
  let J : Matrix ι ι (MvPolynomial σ k) := Matrix.of fun j i ↦ pderiv (e j) (P i)
  let u : ι → MvPolynomial σ k := fun i ↦ arrowEuler w (g i) + g i
  let v : ι → MvPolynomial σ k := fun i ↦ n • g i
  have hvec : J *ᵥ u = J *ᵥ v := by
    funext j
    simpa only [Matrix.mulVec_apply_eq_sum, J, Matrix.of_apply, u, v, mul_comm] using hrow (e j)
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero (M := J) hJ hvec) i

end MvPolynomial
