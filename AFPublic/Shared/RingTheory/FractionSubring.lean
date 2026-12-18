/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.FractionRing

/-! # Fraction fields of larger subrings -/

public section

namespace Subring

/-- A subring containing an image of numerators and denominators for every
element of the ambient field has that field as its fraction field. -/
theorem isFractionRing_of_contains {A F : Type} [CommRing A] [Field F]
    (R : Subring F) (φ : A →+* F) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (h : ∀ a, φ a ∈ R) : IsFractionRing R F := by
  apply IsFractionRing.of_field R F
  intro x
  obtain ⟨a, b, hb, hx⟩ := hφ x
  refine ⟨⟨φ a, h a⟩, ⟨φ b, h b⟩, ?_⟩
  change x = φ a / φ b
  exact (eq_div_iff_mul_eq hb).mpr ((mul_comm _ _).trans hx)

end Subring
