/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.MvPolynomial.Funext
import AFPublic.Shared.RingTheory.MvPolynomial.TranslationDegree
import Mathlib.Tactic

/-! # Ballot inequalities from simultaneous translation -/

public section

noncomputable section

namespace MvPolynomial

open Polynomial in
/-- Translate every variable indexed by `J` by the same indeterminate. -/
@[expose] def translateSum {K α I : Type} [Field K] (s : Finset α) (J : Finset I)
    (b : α → I → ℕ) (c : α → K) (y : I → K) : K[X] :=
  ∑ x ∈ s, (∏ i ∈ J, (Polynomial.X + Polynomial.C (y i)) ^ b x i) * Polynomial.C (c x)

variable {K α I : Type} [Field K] [CharZero K] [Infinite K] [LinearOrder I]
  {s : Finset α} {J : Finset I} {b : α → I → ℕ} {c : α → K} {a : α}

omit [CharZero K] in
private theorem translateSum_ne_zero (ha : a ∈ s) (hc : c a ≠ 0)
    (hmin : ∀ x ∈ s, x ≠ a → ∃ j ∈ J, b a j < b x j ∧
      ∀ i ∈ J, i < j → b a i = b x i) :
    ∃ y, translateSum s J b c y ≠ 0 := by
  let u : α → I →₀ ℕ := fun x => ∑ i ∈ J, Finsupp.single i (b x i)
  have hu (x : α) (i : I) (hi : i ∈ J) : u x i = b x i := by
    simp [u, Finsupp.finsetSum_apply, Finsupp.single_apply, hi]
  let P : MvPolynomial I K := ∑ x ∈ s, monomial (u x) (c x)
  have hP : P.coeff (u a) = c a := by
    unfold P
    rw [coeff_sum, Finset.sum_eq_single_of_mem a ha, coeff_monomial, ite_eq_left rfl]
    intro x hx hxa
    obtain ⟨j, hj, hlt, -⟩ := hmin x hx hxa
    rw [coeff_monomial, ite_eq_right]
    intro he
    rw [← hu a j hj, ← he, hu x j hj] at hlt
    exact lt_irrefl _ hlt
  by_contra! h
  have he : P = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    have hh := congrArg (Polynomial.eval (0 : K)) (h y)
    simp only [translateSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, zero_add, Polynomial.eval_zero] at hh
    simpa [P, u, monomial_sum_index, ← X_pow_eq_monomial, mul_comm] using hh
  exact hc (hP.symm.trans (by simp [he]))

/-- A bound on the translation degree gives every prefix inequality for the
lexicographically least term. At degree zero these are the ballot inequalities. -/
theorem ballot_of_translateSum {p : I → ℕ} {l : ℕ} (ha : a ∈ s) (hc : c a ≠ 0)
    (hmin : ∀ x ∈ s, x ≠ a → ∃ j ∈ J, b a j < b x j ∧
      ∀ i ∈ J, i < j → b a i = b x i)
    (hp : ∀ x ∈ s, ∀ i ∈ J, b x i ≤ p i)
    (hdeg : ∀ y, (translateSum s J b c y).natDegree ≤ l)
    (k : I) (hk : k ∈ J) :
    b a k + 2 * ∑ i ∈ J with i < k, b a i ≤ l + ∑ i ∈ J with i < k, p i := by
  induction J using Finset.strongInductionOn generalizing s l with
  | _ J ih =>
    let i := J.min' ⟨k, hk⟩
    have hi : i ∈ J := Finset.min'_mem _ _
    have hfirst (j : I) (hj : j ∈ J) : i ≤ j := Finset.min'_le _ _ hj
    have hb (x : α) (hx : x ∈ s) : b a i ≤ b x i ∧ b x i ≤ p i := by
      refine ⟨?_, hp x hx i hi⟩
      by_cases h : x = a
      · exact le_of_eq (by rw [h])
      obtain ⟨j, hj, hjlt, he⟩ := hmin x hx h
      rcases (hfirst j hj).eq_or_lt with rfl | hlt
      · exact hjlt.le
      exact (he i hi hlt).le
    let t := s.filter fun x => b x i = b a i
    have hat : a ∈ t := Finset.mem_filter.mpr ⟨ha, rfl⟩
    have ht (x : α) (hx : x ∈ t) (hxne : x ≠ a) :
        ∃ j ∈ J.erase i, b a j < b x j ∧ ∀ z ∈ J.erase i, z < j → b a z = b x z := by
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj, hl, hf⟩ := hmin x hx hxne
      have hji : j ≠ i := by rintro rfl; exact hl.ne he.symm
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hl,
        fun z hz => hf z (Finset.mem_of_mem_erase hz)⟩
    have hstep (y : I → K) (hn : translateSum t (J.erase i) b c y ≠ 0) :
        b a i ≤ l ∧ (translateSum t (J.erase i) b c y).natDegree + 2 * b a i ≤ l + p i := by
      let G := fun x => (∏ j ∈ J.erase i, (Polynomial.X + Polynomial.C (y j)) ^ b x j) *
        Polynomial.C (c x)
      refine Polynomial.natDegree_min_translation (a := fun x => b x i) G hb ?_ hn
      intro u
      refine le_trans (le_of_eq ?_) (hdeg (Function.update y i u))
      apply congrArg Polynomial.natDegree
      unfold translateSum
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold G
      rw [← mul_assoc, ← J.mul_prod_erase _ hi, Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne
        (Finset.ne_of_mem_erase hj)]
    obtain ⟨y, hy⟩ := translateSum_ne_zero hat hc ht
    have hle := (hstep y hy).1
    rcases (hfirst k hk).eq_or_lt with hik | hik
    · have he : J.filter (· < i) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => (hfirst j h.1).not_gt h.2
      rw [← hik, he]
      simpa using hle
    have hnext (y : I → K) :
        (translateSum t (J.erase i) b c y).natDegree ≤ l + p i - 2 * b a i := by
      by_cases hz : translateSum t (J.erase i) b c y = 0
      · simp [hz]
      have := (hstep y hz).2
      lia
    have htail := ih _ (Finset.erase_ssubset hi) hat ht
      (fun x hx z hz => hp x (Finset.mem_filter.mp hx).1 z (Finset.mem_of_mem_erase hz))
      hnext (Finset.mem_erase.mpr ⟨hik.ne', hk⟩)
    have he : J.filter (· < k) = insert i ((J.erase i).filter (· < k)) := by
      ext z
      by_cases hz : z = i <;> simp [hz, hi, hik]
    rw [he, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have := hp a ha i hi
    lia

end MvPolynomial
