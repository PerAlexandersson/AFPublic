/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! # Removing the least power in a simultaneous translation -/

public section

namespace Polynomial

variable {K ι : Type} [Field K] [CharZero K] [Infinite K] {s : Finset ι}
  {a : ι → ℕ} {m p l : ℕ}

private theorem recover_min (G : ι → K[X]) (ha : ∀ i ∈ s, m ≤ a i ∧ a i ≤ p) :
    (∑ i ∈ s with a i = m, G i) =
      ∑ j ∈ Finset.range (p - m + 1),
        (∑ i ∈ s, (X + C (j : K)) ^ (a i - m) * G i) *
        (Lagrange.basis (Finset.range (p - m + 1)) (Nat.cast : ℕ → K) j).comp (-X) := by
  let t := Finset.range (p - m + 1)
  have ht : Set.InjOn (Nat.cast : ℕ → K) t := Nat.cast_injective.injOn
  refine Polynomial.funext fun z ↦ ?_
  let H : K[X] := ∑ i ∈ s, (X + C z) ^ (a i - m) * C ((G i).eval z)
  have hd : H.degree < (t.card : WithBot ℕ) := by
    have hu : H.natDegree ≤ p - m := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_X_add_C, natDegree_C]
      have := ha i hi
      lia
    apply degree_le_natDegree.trans_lt
    rw [show t.card = p - m + 1 from Finset.card_range _]
    exact WithBot.coe_lt_coe.mpr (by lia)
  have hv : H.eval (-z) = ∑ i ∈ s with a i = m, (G i).eval z := by
    rw [Finset.sum_filter]
    unfold H
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases h : a i = m
    · simp [h]
    · have hne : a i - m ≠ 0 := by have := ha i hi; lia
      simp [h, zero_pow hne]
  rw [eval_finsetSum, ← hv]
  have h := congrArg (eval (-z)) (Lagrange.eq_interpolate ht hd)
  refine h.trans ?_
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    eval_comp, eval_neg, eval_X, H, eval_pow, eval_add, t, add_comm z]

/-- If the simultaneous translations have degree at most `l`, the
coefficient of the least first-coordinate exponent `m` has degree at
most `l + p - 2m` in the remaining translation. -/
theorem natDegree_min_translation (G : ι → K[X]) (ha : ∀ i ∈ s, m ≤ a i ∧ a i ≤ p)
    (hdeg : ∀ u : K, (∑ i ∈ s, (X + C u) ^ a i * G i).natDegree ≤ l)
    (hne : (∑ i ∈ s with a i = m, G i) ≠ 0) :
    m ≤ l ∧ (∑ i ∈ s with a i = m, G i).natDegree + 2 * m ≤ l + p := by
  let Q := fun u : K => ∑ i ∈ s, (X + C u) ^ (a i - m) * G i
  have hb (u : K) (hu : Q u ≠ 0) : m + (Q u).natDegree ≤ l := by
    have he : (X + C u) ^ m * Q u = ∑ i ∈ s, (X + C u) ^ a i * G i := by
      unfold Q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (ha i hi).1]
    have h := hdeg u
    rw [← he, natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero u)) hu,
      natDegree_pow, natDegree_X_add_C, mul_one] at h
    exact h
  have hm : m ≤ l := by
    by_contra! h
    apply hne
    rw [recover_min G ha]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left
      (show Q (j : K) = 0 by by_contra hn; have := hb _ hn; lia) _
  have hp : m ≤ p := by
    obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty (show s ≠ ∅ by
      intro he; simp [he] at hne)
    exact (ha i hi).1.trans (ha i hi).2
  refine ⟨hm, ?_⟩
  suffices (∑ i ∈ s with a i = m, G i).natDegree ≤ l - m + (p - m) by lia
  rw [recover_min G ha]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · change (Q (j : K)).natDegree ≤ _
    by_cases hz : Q (j : K) = 0
    · simp [hz]
    have := hb _ hz
    lia
  · rw [natDegree_comp, Lagrange.natDegree_basis Nat.cast_injective.injOn hj]
    simp

end Polynomial
