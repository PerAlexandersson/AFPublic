/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Degree bounds for iterated derivations

When a derivation fixes the variables and maps coefficients to affine-linear
polynomials, each application raises total degree by at most one.
-/

public section

namespace MvPolynomial

section Polynomial

variable {k F σ δ : Type} [Field k] [Field F] [Algebra k F]

local notation "P" => MvPolynomial σ F
local notation "L" => FractionRing P
local notation "ι" => algebraMap P L

private theorem exists_polynomial_deriv (D : Derivation k L L)
    (hc : ∀ a : F, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ι (C a)) = ι q)
    (hx : ∀ i : σ, D (ι (X i)) = 0) (p : P) :
    ∃ q : P, q.totalDegree ≤ p.totalDegree + 1 ∧ D (ι p) = ι q := by
  classical
  choose coeffDeriv hdeg hcoeff using hc
  have hprod (s : Finset σ) (e : σ → ℕ) :
      D (∏ i ∈ s, ι (X i) ^ e i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp [Finset.prod_insert hi, hx, ih]
  have hmonomial (e : σ →₀ ℕ) : D (ι (monomial e (1 : F))) = 0 := by
    rw [← prod_X_pow_eq_monomial, map_prod]
    simpa only [map_pow] using hprod e.support e
  have hterm (e : σ →₀ ℕ) :
      D (ι (monomial e (p.coeff e))) = ι (monomial e 1 * coeffDeriv (p.coeff e)) := by
    rw [show monomial e (p.coeff e) = monomial e 1 * C (p.coeff e) by
      rw [mul_comm, C_mul_monomial, mul_one]]
    simp only [map_mul, D.leibniz, hmonomial, hcoeff, smul_eq_mul, mul_zero, add_zero]
  refine ⟨∑ e ∈ p.support, monomial e 1 * coeffDeriv (p.coeff e), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro e he
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_monomial_le _ _).trans (le_totalDegree he)) (hdeg _))
  calc
    D (ι p) = D (ι (∑ e ∈ p.support, monomial e (p.coeff e))) :=
      congrArg (fun q => D (ι q)) (as_sum p)
    _ = _ := by simp only [map_sum, hterm]

/-- Iterating derivations that fix the variables and have affine-linear values on
coefficients sends a coefficient to a polynomial of degree at most the iteration length. -/
theorem exists_polynomial_iterate (D : δ → Derivation k L L)
    (hc : ∀ j (a : F), ∃ q : P, q.totalDegree ≤ 1 ∧ D j (ι (C a)) = ι q)
    (hx : ∀ j (i : σ), D j (ι (X i)) = 0) (t : List δ) (a : F) :
    ∃ q : P, q.totalDegree ≤ t.length ∧ t.foldr (fun j z => D j z) (ι (C a)) = ι q := by
  induction t with
  | nil => exact ⟨C a, (totalDegree_C a).le, rfl⟩
  | cons j t ih =>
    obtain ⟨p, hp, ht⟩ := ih
    obtain ⟨q, hq, hj⟩ := exists_polynomial_deriv (D j) (hc j) (hx j) p
    exact ⟨q, hq.trans (Nat.add_le_add_right hp 1), by rw [List.foldr_cons, ht, hj]⟩

end Polynomial

/-- A zero pairing remains zero under any iteration of derivations that kill the weights. -/
theorem iterate_pairing_eq_zero {k L δ : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (D : δ → Derivation k L L) (x w : Fin n → L) (hw : ∀ j i, D j (w i) = 0)
    (he : ∑ i, x i * w i = 0) (t : List δ) :
    ∑ i, t.foldr (fun j z => D j z) (x i) * w i = 0 := by
  induction t with
  | nil => exact he
  | cons j t ih =>
    have h := congrArg (D j) ih
    simp only [map_sum, Derivation.leibniz, hw, smul_eq_mul, mul_zero, zero_add, map_zero] at h
    simpa only [List.foldr_cons, mul_comm] using h

end MvPolynomial
