/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.PairSupportHeight
public import Mathlib.Algebra.MvPolynomial.Basic
import AFPublic.Shared.RingTheory.LocalRegularTransfer
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentLocalization
import AFPublic.Shared.RingTheory.MvPolynomial.SeparateRegular
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Height of support for a polynomial pair

For the purity step in `local-extension-blocks-and-residues`, we only need
three regular elements at any prime of height greater than two. We obtain
them as univariate relations after inverting independent coordinates.
-/

public section

namespace MvPolynomial

open RingTheory.Sequence

variable {K σ : Type} [Field K] [Finite σ]

/-- At height greater than two we can find a regular sequence of length three. -/
theorem exists_three_regular (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (hp : 2 < P.height) :
    ∃ t : List (Localization.AtPrime P), 3 ≤ t.length ∧
      IsWeaklyRegular (Localization.AtPrime P) t ∧
      ∀ a ∈ t, a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  obtain ⟨L, β, _, _, φ, Q, hi, hq, hc, hβ, he, hd⟩ := exists_localized_prime P hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := β) (by simpa using hβ)
  obtain ⟨f, hf, hfm⟩ := he (e 0)
  obtain ⟨g, hg, hgm⟩ := he (e 1)
  obtain ⟨h, hh, hhm⟩ := he (e 2)
  have hr := weaklyRegular_of_separate (i := e 0) (j := e 1) (l := e 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    hf hg hh
  obtain ⟨t, ht, ht', hm⟩ :=
    Ideal.exists_regular_of_fractions φ P Q hi hc hd _ hr (by simp [hfm, hgm, hhm])
  exact ⟨t, by rw [← ht]; exact le_rfl, ht', hm⟩

/-- Each minimal support prime of an entry modulo a coprime polynomial
pair has height at most two, even when the pair ideal is nonradical. -/
theorem height_le_two_of_pair_colon {f g a : MvPolynomial σ K}
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hp : P ∈ ((Ideal.span {f, g} : Ideal _).colon {a}).minimalPrimes)
    (hf : f ≠ 0) (hfg : IsRelPrime f g) : P.height ≤ 2 :=
  Ideal.height_le_two_of_mem_minimalPrimes_coprime_pair_colon_of_regular_sequences
    hp hf hfg (exists_three_regular P)

end MvPolynomial
