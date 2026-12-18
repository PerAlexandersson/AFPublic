/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.LocalDenominator
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import AFPublic.Shared.RingTheory.NodeCotangent
import AFPublic.Shared.RingTheory.PowerDescent
import Mathlib.Tactic

/-!
# The conductor of an ordinary double point

For `local-lemma-4`, the equation in the two generators of the
maximal ideal has a unit discriminant. We lower a common denominator
for all powers of an integral element. This proves that the maximal
ideal multiplies every integral element into the original ring.
-/

public section

namespace IsLocalRing

variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "𝔪" => maximalIdeal R

/-- An integral element admits a uniform power denominator in any
nonzero element of the maximal ideal of a one-dimensional local domain. -/
theorem exists_power_denominator (hd : ringKrullDim R ≤ 1) {a : R} (ha : a ∈ 𝔪)
    {z : K} (hz : IsIntegral R z) :
    ∃ n : ℕ, ∀ i : ℕ, ∃ y ∈ 𝔪, algebraMap R K y = algebraMap R K a ^ (n + 1) * z ^ i := by
  obtain ⟨d, hd0, hd'⟩ := hz.isAlmostIntegral
  obtain ⟨n, w, hw⟩ := exists_pow_dvd_of_dim_le_one hd ha
    (mem_nonZeroDivisors_iff_ne_zero.mp hd0)
  refine ⟨n, fun i ↦ ?_⟩
  obtain ⟨v, hv⟩ := hd' i
  rw [Algebra.smul_def] at hv
  refine ⟨a * (w * v), Ideal.mul_mem_right _ _ ha, ?_⟩
  rw [← map_pow, pow_succ, hw, map_mul, map_mul, map_mul, map_mul, hv]
  ring

/-- For an ordinary quadratic node the maximal ideal is contained
in the conductor from the integral closure in the fraction field. -/
theorem node_conductor (hd : ringKrullDim R ≤ 1) {a b c d : R}
    (ha : a ∈ 𝔪) (hb : b ∈ 𝔪) (hne : a ≠ 0)
    (hgen : ∀ x ∈ 𝔪, ∃ u v : R, x = a * u + b * v)
    (hind : ∀ u v : R, a * u + b * v ∈ 𝔪 ^ 2 → u ∈ 𝔪 ∧ v ∈ 𝔪)
    (heq : b ^ 2 = c * a ^ 2 + d * a * b) (hdisc : d ^ 2 + 4 * c ∉ 𝔪)
    {z : K} (hz : IsIntegral R z) {x : R} (hx : x ∈ 𝔪) :
    ∃ y ∈ 𝔪, algebraMap R K y = z * algebraMap R K x := by
  let φ := algebraMap R K
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  have hφ : φ a ≠ 0 := (map_ne_zero_iff φ hinj).mpr hne
  obtain ⟨n, hn⟩ := exists_power_denominator hd ha hz
  obtain ⟨y, hy, hy'⟩ := Ideal.pow_denominator_descent 𝔪 φ hinj hφ
    (Ideal.node_square_descent 𝔪 ha hb hne hgen hind heq hdisc) z n hn 1
  rw [pow_one] at hy'
  obtain ⟨u, v, h⟩ := hgen y hy
  let t := b * u + (c * a + d * b) * v
  have ht : t ∈ 𝔪 := by
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hb)
      (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha)
        (Ideal.mul_mem_left _ _ hb)))
  have he : a * t = b * y := by
    rw [h]
    dsimp only [t]
    linear_combination -v * heq
  have ht' : φ t = φ b * z := by
    apply mul_left_cancel₀ hφ
    rw [← map_mul, he, map_mul, hy']
    ring
  obtain ⟨r, s, hxs⟩ := hgen x hx
  refine ⟨y * r + t * s, Ideal.add_mem _ (Ideal.mul_mem_right _ _ hy)
    (Ideal.mul_mem_right _ _ ht), ?_⟩
  change φ _ = z * φ x
  rw [hxs, map_add, map_add, map_mul, map_mul, map_mul, map_mul, hy', ht']
  ring

end IsLocalRing
