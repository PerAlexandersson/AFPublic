/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Ideal.Defs

/-! # Denominator descent for powers in an ideal -/

public section

namespace Ideal

/-- A square-divisibility test lowers a common denominator for all powers
to the first power of the denominator. -/
theorem pow_denominator_descent {R K : Type} [CommRing R] [Field K]
    (I : Ideal R) (φ : R →+* K) (hinj : Function.Injective φ) {a : R} (ha : φ a ≠ 0)
    (hs : ∀ {y w : R}, y ∈ I → w ∈ I → y ^ 2 = a ^ 2 * w → ∃ t ∈ I, y = a * t)
    (z : K) (n : ℕ) (h : ∀ i : ℕ, ∃ y ∈ I, φ y = φ a ^ (n + 1) * z ^ i) :
    ∀ i : ℕ, ∃ y ∈ I, φ y = φ a * z ^ i := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using h
  | succ n ih =>
    apply ih
    intro i
    obtain ⟨y, hy, hy'⟩ := h i
    obtain ⟨w, hw, hw'⟩ := h (i + i)
    have hsq : y ^ 2 = a ^ 2 * (a ^ n * w) := by
      apply hinj
      simp only [map_pow, map_mul, hy', hw', pow_add, pow_one, pow_two]
      ac_rfl
    obtain ⟨t, ht, hyt⟩ := hs hy (I.mul_mem_left (a ^ n) hw) hsq
    refine ⟨t, ht, mul_left_cancel₀ ha ?_⟩
    have he := congrArg φ hyt
    rw [map_mul, hy'] at he
    calc
      φ a * φ t = φ a ^ (n + 1 + 1) * z ^ i := he.symm
      _ = φ a * (φ a ^ (n + 1) * z ^ i) := by rw [pow_succ' (φ a) (n + 1), mul_assoc]

end Ideal
