/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.FractionSubring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic

/-!
# Localizing a hypersurface inside its function field

We describe the local ring by clearing one denominator and identify
the kernel of the map from the ambient local ring.
-/

public section

namespace RingHom

/-- The subring of fractions regular at `P` is the quotient of the
ambient local ring by the equation `f`. -/
theorem exists_divisorSubring {A F : Type} [CommRing A] [Field F]
    (φ : A →+* F) {f : A} (hker : ∀ a, φ a = 0 ↔ f ∣ a)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    {P : Ideal A} [P.IsPrime] (hf : f ∈ P) :
    ∃ (R : Subring F) (π : Localization.AtPrime P →+* R),
      Function.Surjective π ∧ RingHom.ker π =
        Ideal.span {algebraMap A (Localization.AtPrime P) f} ∧
      (∀ a, (π (algebraMap A (Localization.AtPrime P) a) : F) = φ a) ∧
      (∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y) ∧
      IsLocalRing R ∧ IsFractionRing R F := by
  let S := Localization.AtPrime P
  have hu : ∀ u : P.primeCompl, IsUnit (φ u) := by
    intro u
    refine isUnit_iff_ne_zero.mpr fun h ↦ u.property ?_
    exact Ideal.mem_of_dvd P ((hker _).mp h) hf
  let ψ : S →+* F := IsLocalization.lift hu
  have he (a : A) : ψ (algebraMap A S a) = φ a := IsLocalization.lift_eq hu a
  refine ⟨ψ.range, ψ.rangeRestrict, ψ.rangeRestrict_surjective, ?_, he, ?_,
    IsLocalRing.of_surjective' _ ψ.rangeRestrict_surjective,
    ψ.range.isFractionRing_of_contains φ hφ fun a ↦ ⟨_, he a⟩⟩
  · apply le_antisymm
    · intro z hz
      have hz' : ψ z = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hz)
      obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
      have ha := (IsLocalization.lift_mk'_spec hu a 0 u).mp hz'
      rw [mul_zero] at ha
      rw [Ideal.mem_span_singleton, IsLocalization.mk'_eq_mul_mk'_one]
      exact dvd_mul_of_dvd_left (map_dvd (algebraMap A S) ((hker _).mp ha)) _
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply RingHom.mem_ker.mpr
      exact Subtype.ext ((he f).trans ((hker _).mpr (dvd_refl _)))
  · intro x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
      exact ⟨u, u.property, a, ((IsLocalization.lift_mk'_spec hu a _ u).mp rfl).symm⟩
    · rintro ⟨u, hun, a, ha⟩
      exact ⟨IsLocalization.mk' S a (⟨u, hun⟩ : P.primeCompl),
        (IsLocalization.lift_mk'_spec hu _ _ _).mpr ha.symm⟩

end RingHom
