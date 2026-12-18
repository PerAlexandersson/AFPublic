/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Derivations preserve radicals and minimal primes over differential ideals -/

public section

namespace Derivation

/-- A minimal prime over a differential ideal of a rational algebra is differential.
In the proof of `lem:symbol`, differentiating once lowers the exponent of any
element whose derivative lies outside the prime. -/
theorem minimalPrime_stable {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℤ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I)
    {p : Ideal A} (hp : p ∈ I.minimalPrimes) :
    ∀ x ∈ p, D x ∈ p := by
  intro x hx
  let : p.IsPrime := hp.isPrime
  have hx' : algebraMap A (Localization.AtPrime p) x ∈
      (I.map (algebraMap A (Localization.AtPrime p))).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ p I hp]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := hx'
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl] at hn
  obtain ⟨s, hs, h⟩ := hn
  by_contra hd
  induction n generalizing s with
  | zero =>
    rw [pow_zero, mul_one] at h
    exact hs (hp.le h)
  | succ n ih =>
    have hu : IsUnit ((n + 1 : ℕ) : A) := by
      simpa using (isUnit_iff_ne_zero.mpr (show ((n + 1 : ℕ) : ℚ) ≠ 0 by positivity)).map
        (algebraMap ℚ A)
    refine ih (s ^ 2 * ↑(n + 1) * D x) (p.primeCompl.mul_mem
      (p.primeCompl.mul_mem (p.primeCompl.pow_mem hs 2) (p.notMem_of_isUnit hu)) hd) ?_
    have he : s ^ 2 * ↑(n + 1) * D x * x ^ n =
        s * D (s * x ^ (n + 1)) - D s * (s * x ^ (n + 1)) := by
      rw [D.leibniz, D.leibniz_pow, Nat.add_sub_cancel]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    exact I.sub_mem (I.mul_mem_left _ (hI _ h)) (I.mul_mem_left _ h)

/-- The original Noetherian specialization. -/
theorem minimalPrime_stable_of_ratAlgebra {A : Type*} [CommRing A] [Algebra ℚ A]
    [IsNoetherianRing A] (D : Derivation ℤ A A) (I : Ideal A)
    (hI : ∀ x ∈ I, D x ∈ I) {p : Ideal A} (hp : p ∈ I.minimalPrimes) :
    ∀ x ∈ p, D x ∈ p :=
  D.minimalPrime_stable I hI hp

/-- Stability passes to the intersection of the minimal primes. -/
theorem radical_stable_of_ratAlgebra {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℤ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I) :
    ∀ x ∈ I.radical, D x ∈ I.radical := by
  rw [← Ideal.sInf_minimalPrimes]
  intro x hx
  exact Ideal.mem_sInf.mpr fun _ hp ↦ D.minimalPrime_stable I hI hp x (Ideal.mem_sInf.mp hx hp)

/-- Derivations of a rational algebra preserve nilpotent elements. -/
theorem isNilpotent_apply_of_ratAlgebra {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℤ A A) {x : A} (hx : IsNilpotent x) : IsNilpotent (D x) := by
  exact D.radical_stable_of_ratAlgebra ⊥ (by simp) x hx

end Derivation
