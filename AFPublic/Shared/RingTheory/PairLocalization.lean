/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Pair independence modulo the squared maximal ideal

A pair independent modulo the square of a prime ideal retains that independence after
localizing at the prime. Clearing denominators transfers the relation to the original
ring, where primality allows the denominator factors to be removed from its coefficients.
-/

public section

namespace Localization.AtPrime

variable {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]

local notation "Rₚ" => Localization.AtPrime P
local notation "φ" => algebraMap R Rₚ

/-- Independence of the two coefficients modulo the prime persists in the local ring. -/
theorem pair_independent {f g : R}
    (hi : ∀ a b : R, a * f + b * g ∈ P ^ 2 → a ∈ P ∧ b ∈ P) :
    ∀ a b : Rₚ, a * φ f + b * φ g ∈ IsLocalRing.maximalIdeal Rₚ ^ 2 →
      a ∈ IsLocalRing.maximalIdeal Rₚ ∧ b ∈ IsLocalRing.maximalIdeal Rₚ := by
  intro a b hab
  obtain ⟨a₀, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  obtain ⟨b₀, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ, ← Ideal.map_pow,
    mul_comm (IsLocalization.mk' Rₚ a₀ s), IsLocalization.mul_mk'_eq_mk'_of_mul,
    mul_comm (IsLocalization.mk' Rₚ b₀ t), IsLocalization.mul_mk'_eq_mk'_of_mul,
    ← IsLocalization.mk'_add, IsLocalization.mk'_mem_map_algebraMap_iff P.primeCompl] at hab
  obtain ⟨m, hm, hab⟩ := hab
  have hclear : (m * a₀ * (t : R)) * f + (m * b₀ * (s : R)) * g ∈ P ^ 2 := by
    convert hab using 1
    rw [mul_add]
    ac_rfl
  obtain ⟨ha, hb⟩ := hi _ _ hclear
  have hn (x : R) (d : P.primeCompl) (hx : m * x * (d : R) ∈ P) : x ∈ P := by
    have hP : P.IsPrime := inferInstance
    have hx' := (hP.mem_or_mem hx).resolve_right (Ideal.mem_primeCompl_iff.mp d.property)
    exact (hP.mem_or_mem hx').resolve_left (Ideal.mem_primeCompl_iff.mp hm)
  exact ⟨(IsLocalization.AtPrime.mk'_mem_maximal_iff Rₚ P a₀ s).mpr (hn a₀ t ha),
    (IsLocalization.AtPrime.mk'_mem_maximal_iff Rₚ P b₀ t).mpr (hn b₀ s hb)⟩

end Localization.AtPrime
