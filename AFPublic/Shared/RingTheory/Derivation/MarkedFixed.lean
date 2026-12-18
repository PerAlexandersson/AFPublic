/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MarkedFractions

/-! # The field of definition of a value at the mark -/

public section

namespace ParameterCurve

variable {F E : Type} [Field F] [Field E] {P : Subring E} {ρ : P →+* F} {s : Set E}

/-- An automorphism fixing the values of the generators fixes the marked
values of all fractions, provided no nonzero polynomial expression vanishes. -/
theorem marked_fixed (hs : s ⊆ P)
    (h0 : ∀ a : P, (a : E) ∈ Subring.closure s → ρ a = 0 → a = 0)
    (hunit : ∀ a : P, ρ a ≠ 0 → IsUnit a)
    (τ : F ≃+* F) (hτ : ∀ a : P, (a : E) ∈ s → τ (ρ a) = ρ a)
    (z : P) (hz : (z : E) ∈ Subfield.closure s) : τ (ρ z) = ρ z := by
  let R : Subring E :=
    { carrier := {x | ∃ a : P, (a : E) = x ∧ τ (ρ a) = ρ a}
      zero_mem' := ⟨0, rfl, by rw [map_zero, map_zero]⟩
      one_mem' := ⟨1, rfl, by rw [map_one, map_one]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, by rw [map_add, map_add, ha, hb]⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, by rw [map_neg, map_neg, ha]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, by rw [map_mul, map_mul, ha, hb]⟩ }
  have hr : Subring.closure s ≤ R :=
    Subring.closure_le.mpr fun x hx ↦ ⟨⟨x, hs hx⟩, rfl, hτ _ hx⟩
  have he (x : P) (hx : (x : E) ∈ Subring.closure s) : τ (ρ x) = ρ x := by
    obtain ⟨a, ha, ha'⟩ := hr hx
    exact (show a = x from Subtype.ext ha) ▸ ha'
  obtain ⟨a, ha, _, d, hd, hn, hda⟩ := marked_fractions hs h0 hunit _ hz
  have h := he _ hda
  rw [map_mul, map_mul, he d hd, show a = z from Subtype.ext ha] at h
  exact mul_left_cancel₀ hn h

end ParameterCurve
