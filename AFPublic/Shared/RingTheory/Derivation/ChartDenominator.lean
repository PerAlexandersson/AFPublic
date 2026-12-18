/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Denominators in the full function field of a chart -/

public section

namespace Derivation.LineFrame

/-- If the curve field and the coefficient field generate the ambient field, every element
admits a denominator in the chart over the coefficient field. -/
theorem chart_denominator {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (T : IntermediateField k E)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤) (U W : Subring E) (hu : U ≤ W)
    (hf : ∀ x ∈ T, ∃ d ∈ U, d ≠ 0 ∧ d * x ∈ U) (x : E) :
    ∃ d ∈ chart (⊤ : Subalgebra k F) W, d ≠ 0 ∧ d * x ∈ chart (⊤ : Subalgebra k F) W := by
  let B := chart (⊤ : Subalgebra k F) W
  have hB : U ≤ B := fun _ h ↦ Subring.subset_closure (Or.inr (hu h))
  have hx : x ∈ IntermediateField.adjoin F (T : Set E) := by
    rw [ht]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction F
    (motive := fun x _ ↦ ∃ d ∈ B, d ≠ 0 ∧ d * x ∈ B) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨d, hd, hn, hdy⟩ := hf y hy
    exact ⟨d, hB hd, hn, hB hdy⟩
  · intro a
    refine ⟨1, B.one_mem, one_ne_zero, ?_⟩
    rw [one_mul]
    exact Subring.subset_closure (Or.inl ⟨a, Algebra.mem_top, rfl⟩)
  · intro a b _ _ ha hb
    obtain ⟨d, hd, hn, hda⟩ := ha
    obtain ⟨e, he, hn', heb⟩ := hb
    refine ⟨d * e, B.mul_mem hd he, mul_ne_zero hn hn', ?_⟩
    rw [mul_add]
    refine B.add_mem ?_ ?_
    · rw [mul_comm d e, mul_assoc]
      exact B.mul_mem he hda
    · rw [mul_assoc]
      exact B.mul_mem hd heb
  · intro a _ ha
    by_cases h : a = 0
    · refine ⟨1, B.one_mem, one_ne_zero, ?_⟩
      rw [h, inv_zero, mul_zero]
      exact B.zero_mem
    · obtain ⟨d, hd, hn, hda⟩ := ha
      refine ⟨d * a, hda, mul_ne_zero hn h, ?_⟩
      rwa [mul_assoc, mul_inv_cancel₀ h, mul_one]
  · intro a b _ _ ha hb
    obtain ⟨d, hd, hn, hda⟩ := ha
    obtain ⟨e, he, hn', heb⟩ := hb
    refine ⟨d * e, B.mul_mem hd he, mul_ne_zero hn hn', ?_⟩
    rw [mul_mul_mul_comm]
    exact B.mul_mem hda heb

end Derivation.LineFrame
