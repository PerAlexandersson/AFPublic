/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import AFPublic.Shared.RingTheory.QuotientCotangent

/-! # Derivations on local rings represented by fractions -/

public section

namespace Derivation

/-- A derivation compatible with the original ring preserves its local image.
If it preserves the prime of localization, it also preserves the maximal ideal. -/
theorem local_divisor {A F : Type} [CommRing A] [Field F]
    (D : Derivation ℤ A A) (δ : Derivation ℤ F F) (φ : A →+* F)
    (he : ∀ a, δ (φ a) = φ (D a)) {P : Ideal A} [P.IsPrime]
    (R : Subring F) [IsLocalRing R]
    (hR : ∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y)
    (π : Localization.AtPrime P →+* R) (hπ : Function.Surjective π)
    (hg : ∀ a, (π (algebraMap A (Localization.AtPrime P) a) : F) = φ a) :
    (∀ x : R, δ x.val ∈ R) ∧
      ((∀ a ∈ P, D a ∈ P) → ∀ a ∈ IsLocalRing.maximalIdeal R,
        ∃ b ∈ IsLocalRing.maximalIdeal R, (b : F) = δ (a : F)) := by
  let L := Localization.AtPrime P
  let f : A →+* R := π.comp (algebraMap A L)
  let m := IsLocalRing.maximalIdeal R
  have hf (a : A) : (f a : F) = φ a := hg a
  have hunit (u : A) (hu : u ∉ P) : IsUnit (f u) :=
    (IsLocalization.map_units L (⟨u, Ideal.mem_primeCompl_iff.mpr hu⟩ : P.primeCompl)).map π
  have hmem (a : A) : f a ∈ m ↔ a ∈ P := by
    change algebraMap A L a ∈ m.comap π ↔ a ∈ P
    rw [IsLocalRing.comap_maximal_of_surjective π hπ]
    change a ∈ (IsLocalRing.maximalIdeal L).under A ↔ a ∈ P
    rw [Localization.AtPrime.under_maximalIdeal]
  have hδ (x : R) : ∃ b : R, (b : F) = δ (x : F) ∧
      ((∀ a ∈ P, D a ∈ P) → x ∈ m → b ∈ m) := by
    obtain ⟨u, hu, y, huy⟩ := (hR (x : F)).mp x.property
    have hfrac : f u * x = f y := by
      apply Subtype.ext
      change (f u : F) * (x : F) = (f y : F)
      rwa [hf u, hf y]
    obtain ⟨U, hU⟩ := hunit u hu
    let b : R := (↑U⁻¹ : R) * (f (D y) - x * f (D u))
    have hb : f u * b = f (D y) - x * f (D u) := by
      rw [← hU]
      simp [b, ← mul_assoc]
    have hval : φ u * (b : F) = φ (D y) - (x : F) * φ (D u) := by
      have h := congrArg Subtype.val hb
      change (f u : F) * (b : F) = (f (D y) : F) - (x : F) * (f (D u) : F) at h
      rwa [hf u, hf (D y), hf (D u)] at h
    have hdiff : φ u * δ (x : F) = φ (D y) - (x : F) * φ (D u) := by
      calc
        _ = δ (φ u * (x : F)) - (x : F) * δ (φ u) := by
          rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right]
        _ = _ := by rw [huy, he y, he u]
    have hu0 : φ u ≠ 0 := fun h ↦
      (hunit u hu).ne_zero (Subtype.ext ((hf u).trans h))
    refine ⟨b, mul_left_cancel₀ hu0 (hval.trans hdiff.symm), ?_⟩
    intro hD hx
    have hy : y ∈ P := (hmem y).mp (by rw [← hfrac]; exact m.mul_mem_left _ hx)
    exact m.mul_mem_left _ (m.sub_mem ((hmem (D y)).mpr (hD y hy)) (m.mul_mem_right _ hx))
  constructor
  · intro x
    obtain ⟨b, hb, _⟩ := hδ x
    rw [← hb]
    exact b.property
  · intro hD a ha
    obtain ⟨b, hb, hm⟩ := hδ a
    exact ⟨b, hm hD ha, hb⟩

end Derivation
