/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.EulerGradient
import AFPublic.Shared.RingTheory.MvPolynomial.EulerSpan
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import Mathlib.Tactic

/-!
# Descent along a map of Euler weight one

Let a polynomial map of equal dimensions have nonzero Jacobian.
If its outputs have weight one, any intermediate polynomial algebra
closed under differentiation in those outputs is the output algebra.
In particular no finiteness hypothesis on the polynomial map is needed.
-/

namespace MvPolynomial

/-- Polynomial expressions stable under differentiation in the new
coordinates are polynomials in those coordinates. -/
public theorem le_range_of_gradient_closed {k σ ι : Type} [Field k] [CharZero k]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (w : σ → ℕ)
    (P : ι → MvPolynomial σ k) (e : ι ≃ σ) (hJ : polynomialJacobianMinor P e ≠ 0)
    (hP : ∀ i, arrowEuler w (P i) = P i) (S : Subalgebra k (MvPolynomial σ k))
    (hS : ∀ i, P i ∈ S)
    (hc : ∀ f ∈ S, ∃ g : ι → MvPolynomial σ k, (∀ i, g i ∈ S) ∧
      ∀ j, pderiv j f = ∑ i, g i * pderiv j (P i)) : S ≤ (aeval (R := k) P).range := by
  let T := (aeval (R := k) P).range
  have ht (i : ι) : P i ∈ T := ⟨X i, aeval_X _ _⟩
  have hs (f) (hf : f ∈ S.toSubmodule) : arrowEuler w f ∈ S.toSubmodule := by
    obtain ⟨g, hg, he⟩ := hc f hf
    rw [arrowEuler_of_gradient w P hP f g he]
    exact S.sum_mem fun i _ ↦ S.mul_mem (hg i) (hS i)
  apply LinearMap.le_of_nat_eigenvectors (arrowEuler w) S.toSubmodule T.toSubmodule hs
    (arrowEuler_span w)
  rintro f hf ⟨n, hn⟩
  change f ∈ T
  induction n generalizing f with
  | zero =>
    obtain ⟨g, _, he⟩ := hc f hf
    have hz (i) : g i = 0 := by
      apply LinearMap.eq_zero_of_euler_add (arrowEuler w) (arrowEuler_span w)
      rw [arrowEuler_gradient w P e hJ hP f g he 0 hn i, zero_smul]
    have hd (j) : pderiv j f = 0 := by simp [he, hz]
    rw [eq_C_of_forall_pderiv_eq_zero f hd]
    exact T.algebraMap_mem _
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := hc f hf
    have hgt (i) : g i ∈ T := by
      apply ih (g i) (hg i)
      exact add_right_cancel ((arrowEuler_gradient w P e hJ hP f g he (n + 1) hn i).trans
        (succ_nsmul (g i) n))
    have hm : (n + 1) • f ∈ T := by
      rw [← hn, arrowEuler_of_gradient w P hP f g he]
      exact T.sum_mem fun i _ ↦ T.mul_mem (hgt i) (ht i)
    have hne : ((n + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← Nat.cast_smul_eq_nsmul k] at hm
    change f ∈ T.toSubmodule
    simpa only [inv_smul_smul₀ hne] using T.toSubmodule.smul_mem (((n + 1 : ℕ) : k)⁻¹) hm

end MvPolynomial
