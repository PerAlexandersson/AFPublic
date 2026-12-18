/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.LocalDenominator
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.RingTheory.NodeConductor
import AFPublic.Shared.RingTheory.PowerDescent

/-!
# Normality with a principal maximal ideal in dimension one

The denominator reduction also handles the regular local case of
`local-lemma-4`.
-/

public section

namespace IsLocalRing

/-- An integral element of the fraction field of a local domain of dimension
at most one with principal maximal ideal belongs to the domain. -/
theorem mem_range_of_integral_of_principal {R K : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hd : ringKrullDim R ≤ 1) {a : R} (ha : maximalIdeal R = Ideal.span {a})
    {z : K} (hz : IsIntegral R z) : z ∈ (algebraMap R K).range := by
  let φ := algebraMap R K
  by_cases ha0 : a = 0
  · obtain ⟨d, hd0, hd'⟩ := hz.isAlmostIntegral
    have hunit : IsUnit d := notMem_maximalIdeal.mp (by
      rw [ha, ha0, Ideal.span_singleton_zero, Ideal.mem_bot]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hd0)
    obtain ⟨u, rfl⟩ := hunit
    obtain ⟨v, hv⟩ := hd' 1
    refine ⟨(↑u⁻¹ : R) * v, ?_⟩
    rw [map_mul, hv, Algebra.smul_def, pow_one, ← mul_assoc, ← map_mul, u.inv_mul,
      map_one, one_mul]
  have ham : a ∈ maximalIdeal R := ha.symm ▸ Ideal.mem_span_singleton_self a
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  have hφa : φ a ≠ 0 := (map_ne_zero_iff φ hinj).mpr ha0
  obtain ⟨n, hn⟩ := exists_power_denominator hd ham hz
  have hs {y w : R} (hy : y ∈ maximalIdeal R) (hw : w ∈ maximalIdeal R)
      (heq : y ^ 2 = a ^ 2 * w) : ∃ t ∈ maximalIdeal R, y = a * t := by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp (ha ▸ hy)
    have htw : t ^ 2 = w := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha0)
      rwa [← mul_pow]
    exact ⟨t, (maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem 2 (htw.symm ▸ hw), rfl⟩
  obtain ⟨y, hy, hy'⟩ :=
    Ideal.pow_denominator_descent (maximalIdeal R) φ hinj hφa hs z n hn 1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (ha ▸ hy)
  refine ⟨t, mul_left_cancel₀ hφa ?_⟩
  rw [← map_mul, ← ht, hy', pow_one]

end IsLocalRing
