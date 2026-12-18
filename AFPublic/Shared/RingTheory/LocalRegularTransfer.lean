/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Flat

/-!
# Transfer of regular sequences through fractions

An injective ring map realizing the target elements as fractions with
denominators outside a prime identifies the corresponding localizations.
-/

public section

namespace Ideal

/-- Weakly regular sequences in the target prime transfer to the maximal ideal of the
source localization when the target elements can be expressed using allowed denominators. -/
theorem exists_regular_of_fractions {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (φ : R →+* S) (P : Ideal R) [P.IsPrime]
    (Q : Ideal S) [Q.IsPrime] (hinj : Function.Injective φ) (hc : Q.comap φ = P)
    (hfrac : ∀ a : S, ∃ r s, s ∉ P ∧ φ r = φ s * a)
    (rs : List S) (hr : RingTheory.Sequence.IsWeaklyRegular S rs)
    (hm : ∀ r ∈ rs, r ∈ Q) :
    ∃ t : List (Localization.AtPrime P), rs.length = t.length ∧
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime P) t ∧
      ∀ r ∈ t, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  let B := Localization.AtPrime Q
  let ρ := algebraMap S B
  let : Algebra R B := (ρ.comp φ).toAlgebra
  have hφ {r : R} : φ r ∈ Q ↔ r ∈ P := by
    change r ∈ Q.comap φ ↔ r ∈ P
    rw [hc]
  have hB : IsLocalization P.primeCompl B := by
    refine (isLocalization_iff P.primeCompl B).mpr ⟨?_, ?_, ?_⟩
    · intro s
      exact IsLocalization.map_units B (⟨φ s, fun hs ↦ s.2 (hφ.mp hs)⟩ : Q.primeCompl)
    · intro b
      obtain ⟨⟨a, d⟩, hb⟩ := IsLocalization.surj Q.primeCompl b
      obtain ⟨r, s, hs, hnum⟩ := hfrac a
      obtain ⟨r', s', hs', hden⟩ := hfrac (d : S)
      have hr' : r' ∉ P := by
        intro hr'
        have hprod : φ s' * (d : S) ∈ Q := hden ▸ hφ.mpr hr'
        exact ((inferInstance : Q.IsPrime).mem_or_mem hprod).elim
          (fun h ↦ hs' (hφ.mp h)) d.2
      have hss' : s * r' ∉ P := fun h ↦
        ((inferInstance : P.IsPrime).mem_or_mem h).elim hs hr'
      refine ⟨⟨r * s', ⟨s * r', hss'⟩⟩, ?_⟩
      change b * ρ (φ (s * r')) = ρ (φ (r * s'))
      rw [map_mul φ, map_mul φ, map_mul ρ, map_mul ρ, hden, hnum, map_mul ρ, map_mul ρ]
      calc
        b * (ρ (φ s) * (ρ (φ s') * ρ d)) = (b * ρ d) * ρ (φ s) * ρ (φ s') := by ac_rfl
        _ = ρ a * ρ (φ s) * ρ (φ s') := by rw [hb]
        _ = (ρ (φ s) * ρ a) * ρ (φ s') := by ac_rfl
    · intro r r' he
      have hρ : Function.Injective ρ :=
        IsLocalization.injective (S := B) Q.primeCompl_le_nonZeroDivisors
      obtain rfl : r = r' := hinj (hρ he)
      exact ⟨1, rfl⟩
  let e := (IsLocalization.algEquiv P.primeCompl B A).toRingEquiv
  let : Algebra S A := (e.toRingHom.comp ρ).toAlgebra
  have : IsLocalization Q.primeCompl A :=
    (IsLocalization.isLocalization_iff_of_ringEquiv Q.primeCompl e).mp inferInstance
  refine ⟨rs.map (algebraMap S A), by simp, hr.of_isLocalization A Q.primeCompl, ?_⟩
  intro y hy
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hy
  have hrQ : ρ r ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q B]
    exact Ideal.mem_map_of_mem ρ (hm r hmem)
  change e (ρ r) ∈ IsLocalRing.maximalIdeal A
  exact fun hu ↦ hrQ ((isUnit_map_iff e (ρ r)).mp hu)

end Ideal
