/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.BinaryConductor
import AFPublic.Shared.RingTheory.QuotientCotangent
import AFPublic.Shared.RingTheory.DivisorDimension
import Mathlib.Tactic

/-!
# A quadratic relation before passing to the local quotient

For `local-lemma-4`, the equation defining the divisor may be given
up to a unit in the ambient local ring. Its order is at least two,
so the quotient preserves the cotangent basis.
-/

public section

namespace IsLocalRing

/-- Descend the two ambient parameters through the equation and apply
the conductor estimate in the resulting one-dimensional domain. -/
theorem quotient_node_conductor {S R K : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (π : S →+* R) (hs : Function.Surjective π) (hd : ringKrullDim S ≤ 2)
    {f e a b r s t : S} (hf : f ≠ 0) (hk : RingHom.ker π = Ideal.span {f})
    (hgen : maximalIdeal S = Ideal.span {a, b})
    (hind : ∀ u v : S, u * a + v * b ∈ maximalIdeal S ^ 2 →
      u ∈ maximalIdeal S ∧ v ∈ maximalIdeal S)
    (hu : IsUnit e) (he : e * f = r * a ^ 2 + s * a * b + t * b ^ 2)
    (hdisc : IsUnit (s ^ 2 - 4 * r * t))
    {z : K} (hz : IsIntegral R z) {x : R} (hx : x ∈ maximalIdeal R) :
    ∃ y ∈ maximalIdeal R, algebraMap R K y = z * algebraMap R K x := by
  have ha : a ∈ maximalIdeal S := hgen.symm ▸ Ideal.subset_span (by simp : a ∈ ({a,b} : Set S))
  have hb : b ∈ maximalIdeal S := hgen.symm ▸ Ideal.subset_span (by simp : b ∈ ({a,b} : Set S))
  have hsq : RingHom.ker π ≤ maximalIdeal S ^ 2 := by
    rw [hk, Ideal.span_singleton_le_iff_mem]
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    have hm : e * f ∈ maximalIdeal S ^ 2 := by
      rw [he, pow_two, pow_two, pow_two]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha ha))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ ha) hb))
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hb hb))
    simpa only [← mul_assoc, hw, one_mul] using (maximalIdeal S ^ 2).mul_mem_left w hm
  have hf' : π f = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self f)
  have he' := congrArg π he.symm
  rw [map_mul π e, hf', mul_zero, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_pow] at he'
  have hu' := hdisc.map π
  rw [map_sub, map_pow, map_mul, map_mul, map_ofNat] at hu'
  obtain ⟨hg, hi⟩ := pair_of_surjective π hs hsq hgen hind
  have hm := comap_maximal_of_surjective π hs
  have ha' : π a ∈ maximalIdeal R := show a ∈ (maximalIdeal R).comap π from hm.symm ▸ ha
  have hb' : π b ∈ maximalIdeal R := show b ∈ (maximalIdeal R).comap π from hm.symm ▸ hb
  exact binary_node_conductor (π.ringKrullDim_le_one_of_divisor hs hd hf hf')
    ha' hb' hg hi he' (notMem_maximalIdeal.mpr hu') hz hx

end IsLocalRing
