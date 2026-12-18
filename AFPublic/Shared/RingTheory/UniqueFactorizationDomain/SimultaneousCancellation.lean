/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Clearing all prime denominators at one minimizing ratio -/

public section

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
variable [NormalizationMonoid R]

theorem exists_power_quotient_not_dvd {v s : R} (hv : v ≠ 0) (hs : s ≠ 0)
    (hunit : ¬IsUnit v) (hdiv : ∀ p : R, Prime p → p ∣ v → p ∣ s) :
    ∃ (p : R) (A B : ℕ) (c : R), Prime p ∧ p ∣ v ∧ 0 < A ∧ 0 < B ∧
      s ^ B = v ^ A * c ∧ ¬p ∣ c := by
  classical
  let t := (normalizedFactors v).toFinset
  have ht : t.Nonempty := by
    obtain ⟨p, hp⟩ := exists_mem_normalizedFactors hv hunit
    exact ⟨p, Multiset.mem_toFinset.mpr hp⟩
  have hprime (p : R) (hp : p ∈ t) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hvp (p : R) (hp : p ∈ t) : p ∣ v :=
    dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
  have hpos (p : R) (hp : p ∈ t) : 0 < multiplicity p v :=
    multiplicity_pos_of_dvd (hvp p hp) (FiniteMultiplicity.of_prime_left (hprime p hp) hv)
  obtain ⟨p, hp, hmin⟩ := t.exists_min_image
    (fun q ↦ (multiplicity q s : ℚ) / multiplicity q v) ht
  let A := multiplicity p s
  let B := multiplicity p v
  have hA : 0 < A := multiplicity_pos_of_dvd (hdiv p (hprime p hp) (hvp p hp))
    (FiniteMultiplicity.of_prime_left (hprime p hp) hs)
  have hB : 0 < B := hpos p hp
  have hbound (q : R) (hq : Prime q) : A * multiplicity q v ≤ B * multiplicity q s := by
    by_cases hqv : q ∣ v
    · obtain ⟨q', hq', hassoc⟩ := exists_mem_normalizedFactors_of_dvd hv hq.irreducible hqv
      have hq't : q' ∈ t := Multiset.mem_toFinset.mpr hq'
      have hh := (div_le_div_iff₀
        (show (0 : ℚ) < multiplicity p v by exact_mod_cast hB)
        (show (0 : ℚ) < multiplicity q' v by exact_mod_cast hpos q' hq't)).mp
          (hmin q' hq't)
      have hvq : multiplicity q' v = multiplicity q v :=
        multiplicity_eq_of_associated_left hassoc
      have hsq : multiplicity q' s = multiplicity q s :=
        multiplicity_eq_of_associated_left hassoc
      rw [hvq, hsq] at hh
      exact_mod_cast (show (A : ℚ) * multiplicity q v ≤
        (B : ℚ) * multiplicity q s by simpa only [A, B, mul_comm] using hh)
    · simp [multiplicity_eq_zero_of_not_dvd hqv]
  have hd : v ^ A ∣ s ^ B := by
    apply (dvd_iff_multiplicity_le (pow_ne_zero _ hv) (pow_ne_zero _ hs)).mpr
    intro q hq
    simpa only [multiplicity_pow hq] using hbound q hq
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by intro hz; rw [hz, mul_zero] at hc; exact pow_ne_zero B hs hc
  have hzero : multiplicity p c = 0 := by
    have he := congrArg (multiplicity p) hc
    rw [multiplicity_pow (hprime p hp),
      multiplicity_mul (hprime p hp)
        (FiniteMultiplicity.of_prime_left (hprime p hp) (mul_ne_zero (pow_ne_zero A hv) hc0)),
      multiplicity_pow (hprime p hp)] at he
    change B * A = A * B + multiplicity p c at he
    nlinarith
  exact ⟨p, A, B, c, hprime p hp, hvp p hp, hA, hB, hc,
    (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left (hprime p hp) hc0)).mp hzero⟩

end UniqueFactorizationMonoid
