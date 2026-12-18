/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic

/-! # Evaluation of fractions from a generated subfield -/

public section

namespace ParameterCurve

/-- If evaluation detects zero on the generating ring, its fractions have representatives
with invertible denominators and evaluation still detects zero. -/
theorem marked_fractions {F E : Type} [Field F] [Field E] {P : Subring E} {ρ : P →+* F}
    {s : Set E} (hs : s ⊆ P)
    (h0 : ∀ a : P, (a : E) ∈ Subring.closure s → ρ a = 0 → a = 0)
    (hunit : ∀ a : P, ρ a ≠ 0 → IsUnit a) (x : E) (hx : x ∈ Subfield.closure s) :
    ∃ a : P, (a : E) = x ∧ (ρ a = 0 → a = 0) ∧
      ∃ d : P, (d : E) ∈ Subring.closure s ∧ ρ d ≠ 0 ∧
        (↑(d * a) : E) ∈ Subring.closure s := by
  by_cases hx0 : x = 0
  · subst x
    refine ⟨0, rfl, fun _ ↦ rfl, 1, (Subring.closure s).one_mem, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [mul_zero]
      exact (Subring.closure s).zero_mem
  obtain ⟨b, hb, d, hd, he⟩ := Subfield.mem_closure_iff.mp hx
  have hd0 : d ≠ 0 := by
    intro h
    apply hx0
    rw [← he, h, div_zero]
  have hle : Subring.closure s ≤ P := Subring.closure_le.mpr hs
  let B : P := ⟨b, hle hb⟩
  let D : P := ⟨d, hle hd⟩
  have hρD : ρ D ≠ 0 := fun h ↦ hd0 (congrArg Subtype.val (h0 D hd h))
  obtain ⟨u, hu⟩ := hunit D hρD
  let a : P := B * (↑u⁻¹ : P)
  have hda : D * a = B := by
    change D * (B * (↑u⁻¹ : P)) = B
    rw [← hu, mul_left_comm, Units.mul_inv, mul_one]
  have ha : (a : E) = x := by
    apply mul_left_cancel₀ hd0
    have hab : d * (a : E) = b := congrArg Subtype.val hda
    rw [hab]
    exact ((div_eq_iff hd0).mp he).trans (mul_comm x d)
  refine ⟨a, ha, ?_, D, hd, hρD, ?_⟩
  · intro hρa
    have hρB : ρ B = 0 := by rw [← hda, map_mul, hρa, mul_zero]
    have hB : B = 0 := h0 B hb hρB
    change B * (↑u⁻¹ : P) = 0
    rw [hB, zero_mul]
  · rw [hda]
    exact hb

end ParameterCurve
