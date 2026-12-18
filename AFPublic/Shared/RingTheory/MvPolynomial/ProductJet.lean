/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FirstVariation
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The quadratic coefficient of a product on a line

Two vanishing factors force the constant and linear coefficients to vanish. The quadratic
coefficient is the product of their first variations and the remaining factor at the
base point. Constant and linear vanishing are preserved by linear combinations.
-/

public section

namespace MvPolynomial

open scoped Polynomial

variable {k σ : Type} [Field k]

private theorem coeff_two_mul (p q : k[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]
  rfl

/-- The first potentially nonzero line coefficient of a product with two vanishing
factors is the product of the two first variations and the remaining factor. -/
theorem lineAt_product_jet (x v : σ → k) (f g r : MvPolynomial σ k)
    (hf : eval x f = 0) (hg : eval x g = 0) :
    (lineAt x v (f * g * r)).coeff 0 = 0 ∧
    (lineAt x v (f * g * r)).coeff 1 = 0 ∧
    (lineAt x v (f * g * r)).coeff 2 =
      (lineAt x v f).coeff 1 * (lineAt x v g).coeff 1 * eval x r := by
  rw [map_mul, map_mul]
  simp [Polynomial.mul_coeff_one, coeff_two_mul, coeff_zero_lineAt, hf, hg]

/-- A span of products with two vanishing factors vanishes to first order on every line
through the base point. -/
theorem lineAt_span_singular {S : Set (MvPolynomial σ k)} {p : MvPolynomial σ k}
    (x : σ → k) (h : p ∈ Submodule.span k S)
    (hs : ∀ q ∈ S, ∃ f g r, eval x f = 0 ∧ eval x g = 0 ∧ q = f * g * r) :
    eval x p = 0 ∧ ∀ v, (lineAt x v p).coeff 1 = 0 := by
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨f, g, r, hf, hg, rfl⟩ := hs q hq
    exact ⟨by simp [hf], fun v ↦ (lineAt_product_jet x v f g r hf hg).2.1⟩
  | zero => simp
  | add p q _ _ hp hq =>
    refine ⟨by simp [hp.1, hq.1], fun v ↦ ?_⟩
    rw [map_add, Polynomial.coeff_add, hp.2 v, hq.2 v, add_zero]
  | smul a p _ hp =>
    refine ⟨by rw [smul_eval, hp.1, mul_zero], fun v ↦ ?_⟩
    change Polynomial.lcoeff k 1 (lineAt x v (a • p)) = 0
    rw [map_smul, map_smul]
    change a • (lineAt x v p).coeff 1 = 0
    rw [hp.2 v, smul_zero]

end MvPolynomial
