/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Specializing primes strictly below a prime of height at most two -/

public section

namespace MvPolynomial

/-- If a specialization sends a height-one prime into nonunits and sends one of its
elements to an irreducible, that irreducible divides every specialized element of the prime. -/
theorem specialization_dvd_of_prime_lt_two {σ R : Type} [Finite σ] [CommRing R]
    {I J : Ideal (MvPolynomial σ ℚ)} [I.IsPrime] [J.IsPrime] (hlt : I < J) (hh : J.height ≤ 2)
    (φ : MvPolynomial σ ℚ →+* R) (hproper : ∀ p ∈ I, ¬IsUnit (φ p))
    {f : MvPolynomial σ ℚ} (hf : f ∈ I) (hi : Irreducible (φ f)) :
    ∀ p ∈ I, φ f ∣ φ p := by
  have hne : I.height ≠ 0 := by
    intro h
    have hbot := Ideal.height_eq_zero_iff_eq_bot.mp h
    have hf0 : f = 0 := by simpa [hbot] using hf
    exact hi.ne_zero (by simp [hf0])
  have hlt' := (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt).trans_le hh
  have hle : I.height ≤ 1 := by
    simpa only [Nat.cast_one] using
      (ENat.lt_natCast_add_one_iff (n := 1)).mp
        (by simpa only [Nat.cast_one, one_add_one_eq_two] using hlt')
  obtain ⟨g, hg⟩ :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hle
      (Order.one_le_iff_ne_zero.mpr hne))
  have hgI : g ∈ I := by
    rw [hg]
    exact Ideal.subset_span (by simp)
  have hgD (p : MvPolynomial σ ℚ) (hp : p ∈ I) : φ g ∣ φ p := by
    rw [hg] at hp
    exact map_dvd φ (Ideal.mem_span_singleton.mp hp)
  have ha := (hi.dvd_iff.mp (hgD f hf)).resolve_left (hproper g hgI)
  exact fun p hp ↦ ha.dvd.trans (hgD p hp)

end MvPolynomial
