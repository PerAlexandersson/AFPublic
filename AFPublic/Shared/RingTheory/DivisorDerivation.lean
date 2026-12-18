/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.FractionSubring
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Localization
import Mathlib.Tactic

/-!
# Derivations of the function field of a divisor

A velocity preserving the equation up to a multiple induces a
derivation on the quotient and hence on its field of fractions.
We use Tau Ceti's `extendOfIsLocalization` at revision d91980bd.
-/

public section

namespace Derivation

variable {A F : Type} [CommRing A] [Field F]

/-- Descend a tangent derivation to the function field specified by `φ`. -/
theorem exists_on_divisor (D : Derivation ℤ A A) (φ : A →+* F)
    {f : A} (hker : ∀ a, φ a = 0 ↔ f ∣ a)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) (hf : f ∣ D f) :
    ∃ δ : Derivation ℤ F F, ∀ a, δ (φ a) = φ (D a) := by
  let R := φ.range
  let π := φ.rangeRestrict
  have hs : Function.Surjective π := φ.rangeRestrict_surjective
  choose g hg using hs
  have hd {a b : A} (hab : π a = π b) : φ (D a) = φ (D b) := by
    have hz : φ (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hab
    obtain ⟨x, hx⟩ := (hker _).mp hz
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hx, leibniz, smul_eq_mul, smul_eq_mul, hker]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hf _)
  let d : R →+ F := {
    toFun := fun x ↦ φ (D (g x))
    map_zero' := by
      rw [hd (show π (g 0) = π 0 by rw [hg, map_zero]), map_zero, map_zero]
    map_add' := by
      intro x y
      rw [hd (show π (g (x + y)) = π (g x + g y) by rw [hg, map_add, hg, hg]),
        map_add, map_add]
  }
  have he (a : A) : d (π a) = φ (D a) := hd (hg _)
  let d' : Derivation ℤ R F := {
    toFun := d
    map_add' := map_add d
    map_smul' := fun n x ↦ map_zsmul d n x
    map_one_eq_zero' := by
      change d 1 = 0
      rw [← map_one π, he, map_one_eq_zero, map_zero]
    leibniz' := by
      intro x y
      obtain ⟨a, rfl⟩ := φ.rangeRestrict_surjective x
      obtain ⟨b, rfl⟩ := φ.rangeRestrict_surjective y
      change d (π a * π b) = π a • d (π b) + π b • d (π a)
      rw [← map_mul, he, he, he, leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      rfl
  }
  let : IsFractionRing R F := R.isFractionRing_of_contains φ hφ fun a ↦ ⟨a, rfl⟩
  refine ⟨d'.extendOfIsLocalization (nonZeroDivisors R), fun a ↦ ?_⟩
  exact (extendOfIsLocalization_algebraMap (nonZeroDivisors R) d' (π a) (T := F)).trans (he a)

end Derivation
