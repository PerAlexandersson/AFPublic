/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Tactic.Ring

/-! # Derivations preserve minimal primes over differential ideals -/

public section

namespace Derivation

/-- Over a rational algebra, a derivation preserving an ideal also preserves each of its
minimal primes. -/
theorem mem_of_minimal_prime {R : Type*} [CommRing R] [Algebra ℚ R]
    (δ : Derivation ℤ R R) {I P : Ideal R} (hI : ∀ x ∈ I, δ x ∈ I)
    (hp : P ∈ I.minimalPrimes) (x : R) (hx : x ∈ P) : δ x ∈ P := by
  let : P.IsPrime := hp.isPrime
  let L := Localization.AtPrime P
  have hr : algebraMap R L x ∈ (I.map (algebraMap R L)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := L) P I hp]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L] at hn
  obtain ⟨u, hu, hux⟩ := hn
  by_contra hdx
  have hlower : ∀ m : ℕ, ∀ v : R, v ∉ P → v * x ^ m ∉ I := by
    intro m
    induction m with
    | zero =>
      intro v hv h
      exact hv (hp.le (by simpa only [pow_zero, mul_one] using h))
    | succ m ih =>
      intro v hv h
      have hunit : IsUnit ((m + 1 : ℕ) : ℚ) :=
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)).isUnit
      have hc : ((m + 1 : ℕ) : R) ∉ P := P.notMem_of_isUnit (by
        simpa only [_root_.map_natCast] using hunit.map (algebraMap ℚ R))
      have hterm : ((m + 1 : ℕ) : R) * v * δ x ∉ P := fun H =>
        (hp.isPrime.mem_or_mem ((hp.isPrime.mem_or_mem H).resolve_right hdx)).elim hc hv
      have hsum : δ v * x + ((m + 1 : ℕ) : R) * v * δ x ∉ P := fun H =>
        hterm (by
          simpa only [add_sub_cancel_left] using P.sub_mem H (P.mul_mem_left (δ v) hx))
      apply ih _ hsum
      have hd : δ (v * x ^ (m + 1)) = (δ v * x + ((m + 1 : ℕ) : R) * v * δ x) * x ^ m := by
        rw [δ.leibniz, δ.leibniz_pow, Nat.add_sub_cancel]
        simp only [nsmul_eq_mul, smul_eq_mul, pow_succ x m]
        ring
      rw [← hd]
      exact hI _ h
  exact hlower n u (Ideal.mem_primeCompl_iff.mp hu) hux

end Derivation
