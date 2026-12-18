/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Cotangent generators under a local quotient -/

public section

namespace IsLocalRing

/-- A surjection of local rings pulls the target maximal ideal back to the source maximal ideal. -/
theorem comap_maximal_of_surjective {S R : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] (π : S →+* R) (hs : Function.Surjective π) :
    (maximalIdeal R).comap π = maximalIdeal S := by
  let := IsLocalHom.of_surjective π hs
  exact maximalIdeal_comap π

/-- A quotient by an ideal in the square of the maximal ideal preserves a generating pair
and its independence in the cotangent space. -/
theorem pair_of_surjective {S R : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] (π : S →+* R) (hs : Function.Surjective π)
    (hk : RingHom.ker π ≤ maximalIdeal S ^ 2) {a b : S}
    (hgen : maximalIdeal S = Ideal.span {a, b})
    (hind : ∀ u v : S, u * a + v * b ∈ maximalIdeal S ^ 2 →
      u ∈ maximalIdeal S ∧ v ∈ maximalIdeal S) :
    (∀ x ∈ maximalIdeal R, ∃ u v : R, x = π a * u + π b * v) ∧
      (∀ u v : R, π a * u + π b * v ∈ maximalIdeal R ^ 2 →
        u ∈ maximalIdeal R ∧ v ∈ maximalIdeal R) := by
  have hcomap := comap_maximal_of_surjective π hs
  have hmap := map_maximalIdeal_of_surjective π hs
  have hsq : (maximalIdeal R ^ 2).comap π = maximalIdeal S ^ 2 := by
    rw [← hmap, ← Ideal.map_pow, Ideal.comap_map_of_surjective π hs,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hk]
  constructor
  · intro x hx
    obtain ⟨s, rfl⟩ := hs x
    have hpre : s ∈ (maximalIdeal R).comap π := hx
    rw [hcomap, hgen] at hpre
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hpre
    refine ⟨π u, π v, ?_⟩
    have he := congrArg π huv.symm
    rw [map_add, map_mul, map_mul, mul_comm (π u) (π a), mul_comm (π v) (π b)] at he
    exact he
  · intro u v huv
    obtain ⟨s, rfl⟩ := hs u
    obtain ⟨t, rfl⟩ := hs v
    have hpre : s * a + t * b ∈ (maximalIdeal R ^ 2).comap π := by
      change π (s * a + t * b) ∈ maximalIdeal R ^ 2
      rw [map_add, map_mul, map_mul, mul_comm (π s) (π a), mul_comm (π t) (π b)]
      exact huv
    rw [hsq] at hpre
    obtain ⟨hu, hv⟩ := hind s t hpre
    rw [← hcomap] at hu hv
    exact ⟨hu, hv⟩

end IsLocalRing
