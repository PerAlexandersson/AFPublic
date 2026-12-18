/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LatticePaths.JacobiTrudi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset

/-!
# Flagged skew Kostka numbers

For a skew shape `λ/μ`, row flags `a, b` and a content vector `α : ℕ →₀ ℕ`, the flagged skew
Kostka number `K_{λ/μ,α}(a, b)` (`LatticePath.flaggedSkewKostka`) counts the flagged tableaux of
`LatticePath.flaggedTableaux` whose content (`LatticePath.flaggedContent`, the number of entries
equal to each letter) is `α`.  Letters are natural numbers; in the paper's convention the
alphabet is `1, …, m` and the flags satisfy `1 ≤ a_j ≤ b_j ≤ m`.

It is the coefficient of `x^α` in the flagged skew Schur polynomial
(`LatticePath.coeff_flaggedSkewSchur`).
-/

@[expose] public section

open Finset

namespace LatticePath

variable {m : ℕ}

/-- The content of a flagged tableau: `flaggedContent T i` is the number of entries equal to
`i`. -/
def flaggedContent {lam μ : Fin m → ℕ} (T : ∀ i : Fin m, Sym ℕ (lam i - μ i)) : ℕ →₀ ℕ :=
  Multiset.toFinsupp (∑ i, (T i : Multiset ℕ))

/-- The flagged skew Kostka number `K_{λ/μ,α}(a, b)`: the number of flagged tableaux of shape
`λ/μ` with row flags `a, b` and content `α`. -/
def flaggedSkewKostka (lam μ a b : Fin m → ℕ) (α : ℕ →₀ ℕ) : ℕ :=
  #{T ∈ flaggedTableaux lam μ a b | flaggedContent T = α}

/-- Membership in `flaggedTableaux`, unfolded: entries of row `i` lie in `[a_i, b_i]`, and
columns increase strictly. -/
theorem mem_flaggedTableaux {lam μ a b : Fin m → ℕ} {T : ∀ i : Fin m, Sym ℕ (lam i - μ i)} :
    T ∈ flaggedTableaux lam μ a b ↔
      (∀ i, ∀ y ∈ T i, a i ≤ y ∧ y ≤ b i) ∧
      ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ c < lam j, μ i ≤ c → c < lam i → μ j ≤ c →
        ((T i : Multiset ℕ).sort (· ≤ ·)).getD (c - μ i) 0 <
          ((T j : Multiset ℕ).sort (· ≤ ·)).getD (c - μ j) 0 := by
  simp only [flaggedTableaux, mem_filter, Fintype.mem_piFinset, mem_sym_iff, mem_Icc]

/-- The multiplicity of `k` in a tableau is the sum of its multiplicities in the rows. -/
theorem flaggedContent_apply {lam μ : Fin m → ℕ} (T : ∀ i : Fin m, Sym ℕ (lam i - μ i))
    (k : ℕ) : flaggedContent T k = ∑ i, (T i : Multiset ℕ).count k := by
  rw [flaggedContent, Multiset.toFinsupp_apply, Multiset.count_sum']

/-- The product of the variables indexed by a multiset is the monomial of its multiplicities. -/
theorem prod_map_X {R : Type*} [CommSemiring R] (s : Multiset ℕ) :
    (s.map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod =
      MvPolynomial.monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- The flagged skew Kostka number is the coefficient of `x^α` in the flagged skew Schur
polynomial `s_{λ/μ}(a, b)` in the variables `x_0, x_1, …`. -/
theorem coeff_flaggedSkewSchur {R : Type*} [CommSemiring R] (lam μ a b : Fin m → ℕ)
    (α : ℕ →₀ ℕ) :
    (flaggedSkewSchur (MvPolynomial.X : ℕ → MvPolynomial ℕ R) lam μ a b).coeff α =
      flaggedSkewKostka lam μ a b α := by
  have hT : ∀ T : ∀ i : Fin m, Sym ℕ (lam i - μ i),
      ∏ i, ((T i : Multiset ℕ).map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod =
        MvPolynomial.monomial (flaggedContent T) 1 := by
    intro T
    simp only [prod_map_X]
    rw [flaggedContent, map_sum, MvPolynomial.monomial_sum_one]
  simp only [flaggedSkewSchur, hT, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    flaggedSkewKostka]
  rw [sum_boole]

end LatticePath
