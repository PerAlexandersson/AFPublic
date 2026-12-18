/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Derivatives of polynomial evaluations on two coordinate families -/

public section

namespace Derivation

open MvPolynomial

variable {k K σ τ I : Type} [Field k] [Field K] [Algebra k K]

/-- A relative derivation that kills all the coordinates also kills polynomial evaluations
at those coordinates. -/
theorem aeval_eq_zero_of_fixed {D : Derivation ℤ K K} (hD : D ∈ relative k K)
    {y : τ → K} (hy : ∀ j, D (y j) = 0) (p : MvPolynomial τ k) : D (aeval y p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact (mem_relative D).mp hD a
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp => simp only [map_mul, aeval_X, leibniz, hy, hp, smul_zero, add_zero]

/-- A common scalar for the derivatives of the left factors is also the scalar for
the derivative of their sum of products when the right coordinates are fixed. -/
theorem sum_products_variation [Fintype I] (x : σ → K)
    (f : I → MvPolynomial σ k) (g : I → MvPolynomial τ k)
    (D : Derivation ℤ K K) (hD : D ∈ relative k K) (c : K)
    (h : ∀ i, D (aeval x (f i)) = c * aeval x (f i)) (y : τ → K) (hy : ∀ j, D (y j) = 0) :
    D (aeval (Sum.elim x y) (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))) =
      c * aeval (Sum.elim x y) (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) := by
  simp only [map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [leibniz, aeval_eq_zero_of_fixed hD hy, h, smul_zero, zero_add, smul_eq_mul]
  ac_rfl

end Derivation
