/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Comparing two lifts at a simple branch

Suppose a polynomial map has a rational inverse modulo a prime divisor.
If the pullback of a base equation has order two, distinct lifts at the
same generic point of the divisor have opposite leading terms.
-/

public section

namespace MvPolynomial

variable {k A K σ ι : Type} [Field k] [CommRing A] [IsDomain A] [Field K]

local notation "R" => MvPolynomial σ k

omit [IsDomain A] in
private theorem eq_on_aeval (P : ι → R) (p q : R →+* A)
    (hs : ∀ t, p (C t) = q (C t)) (hp : ∀ i, p (P i) = q (P i))
    (f : MvPolynomial ι k) : p (aeval P f) = q (aeval P f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hs a
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, aeval_X, hf, hp]

private theorem diff_product (p q : R →+* A) (δ : A) (hδ : δ ≠ 0)
    (Δ : R → A) (hΔ : ∀ f, p f - q f = δ * Δ f) (f g : R) :
    Δ (f * g) = Δ f * p g + q f * Δ g := by
  apply mul_left_cancel₀ hδ
  rw [← hΔ, map_mul, map_mul, mul_add, ← mul_assoc, ← hΔ, mul_left_comm δ, ← hΔ]
  ring

private theorem diff_parameter (P : ι → R) (D : R)
    (hinv : ∀ i : σ, ∃ u v : MvPolynomial ι k, ¬ D ∣ aeval P v ∧ D ∣ X i * aeval P v - aeval P u)
    (p q : R →+* A) (hs : ∀ t, p (C t) = q (C t)) (hp : ∀ i, p (P i) = q (P i))
    (r : A →+* K) (hr : ∀ f, r (p f) = r (q f)) (hd : ∀ f, r (p f) = 0 ↔ D ∣ f)
    (δ : A) (hδ : δ ≠ 0) (Δ : R → A) (hΔ : ∀ f, p f - q f = δ * Δ f)
    (hn : ∃ i, Δ (X i) = 1) : r (Δ D) ≠ 0 := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨u, v, hv, b, hb⟩ := hinv i
  have he : Δ (D * b) = p (aeval P v) := by
    apply mul_left_cancel₀ hδ
    have hu := eq_on_aeval P p q hs hp
    have hx : p (X i) - q (X i) = δ := by rw [hΔ, hi, mul_one]
    rw [← hΔ, ← hb, map_sub, map_sub, map_mul, map_mul, ← hu, ← hu,
      sub_sub_sub_cancel_right, ← sub_mul, hx]
  have hz : r (q D) = 0 := (hr D).symm.trans ((hd D).mpr dvd_rfl)
  intro h
  apply hv
  apply (hd _).mp
  rw [← he, diff_product p q δ hδ Δ hΔ, map_add, map_mul, map_mul, hz, h,
    zero_mul, zero_mul, zero_add]

/-- At a double branch with a rational inverse on the critical divisor,
the two values of its equation have ratio reducing to minus one. -/
theorem opposite_of_normalized_difference (P : ι → R) (D : R)
    (hinv : ∀ i : σ, ∃ u v : MvPolynomial ι k, ¬ D ∣ aeval P v ∧ D ∣ X i * aeval P v - aeval P u)
    (g : MvPolynomial ι k) (h₂ : D ^ 2 ∣ aeval P g) (h₃ : ¬ D ^ 3 ∣ aeval P g)
    (p q : R →+* A) (hs : ∀ t, p (C t) = q (C t)) (hp : ∀ i, p (P i) = q (P i))
    (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hr : ∀ f, r (p f) = r (q f)) (hd : ∀ f, r (p f) = 0 ↔ D ∣ f)
    (δ : A) (hδ : δ ≠ 0) (Δ : R → A) (hΔ : ∀ f, p f - q f = δ * Δ f)
    (hn : ∃ i, Δ (X i) = 1) : ∃ c : A, r c = -1 ∧ p D = c * q D := by
  have ha := diff_parameter P D hinv p q hs hp r hr hd δ hδ Δ hΔ hn
  obtain ⟨b, hb⟩ := h₂
  have hbn : r (p b) ≠ 0 := by
    intro hz
    apply h₃
    rw [hb, pow_succ D 2]
    exact mul_dvd_mul_left _ ((hd b).mp hz)
  have he : Δ (D ^ 2 * b) = 0 := by
    apply mul_left_cancel₀ hδ
    rw [← hΔ, ← hb, eq_on_aeval P p q hs hp, sub_self, mul_zero]
  rw [sq, diff_product p q δ hδ Δ hΔ, diff_product p q δ hδ Δ hΔ, map_mul] at he
  have hunit := hu _ (show r (Δ D * p b) ≠ 0 by rw [map_mul]; exact mul_ne_zero ha hbn)
  obtain ⟨t, ht⟩ := hunit.exists_right_inv
  refine ⟨-1 - q D * Δ b * t, ?_, ?_⟩
  · rw [map_sub, map_neg, map_one, map_mul, map_mul, ← hr, (hd D).mpr dvd_rfl,
      zero_mul, zero_mul, sub_zero]
  · linear_combination t * he - (p D + q D) * ht

end MvPolynomial
