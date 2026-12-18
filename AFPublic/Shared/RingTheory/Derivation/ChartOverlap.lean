/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartFraction
public import AFPublic.Shared.RingTheory.Derivation.FrameOverlap

/-! # Overlap charts after extending the coefficient ring -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

private theorem chart_clear_overlap (M : Subalgebra k F) {U W : Subring E}
    (hw : ∀ x ∈ W, ∃ d ∈ U, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U)
    (x : E) (hx : x ∈ chart M W) :
    ∃ d ∈ U, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ chart M U := by
  have hU : U ≤ chart M U := fun _ h ↦ Subring.subset_closure (Or.inr h)
  have h₁ : (1 : E)⁻¹ ∈ W := by rw [inv_one]; exact W.one_mem
  change x ∈ Subring.closure _ at hx
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · refine ⟨1, U.one_mem, one_ne_zero, h₁, ?_⟩
      rw [one_mul]
      exact Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
    · obtain ⟨d, hd, hn, hi, hdy⟩ := hw _ hy
      exact ⟨d, hd, hn, hi, hU hdy⟩
  | zero =>
    exact ⟨1, U.one_mem, one_ne_zero, h₁, by rw [mul_zero]; exact (chart M U).zero_mem⟩
  | one =>
    exact ⟨1, U.one_mem, one_ne_zero, h₁, by rw [one_mul]; exact (chart M U).one_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨d, hd, hn, hi, hda⟩ := ha
    obtain ⟨e, he, hn', hi', heb⟩ := hb
    refine ⟨d * e, U.mul_mem hd he, mul_ne_zero hn hn', ?_, ?_⟩
    · rw [mul_inv_rev]
      exact W.mul_mem hi' hi
    rw [mul_add]
    refine (chart M U).add_mem ?_ ?_
    · rw [mul_comm d e, mul_assoc]
      exact (chart M U).mul_mem (hU he) hda
    · rw [mul_assoc]
      exact (chart M U).mul_mem (hU hd) heb
  | neg a _ ha =>
    obtain ⟨d, hd, hn, hi, hda⟩ := ha
    exact ⟨d, hd, hn, hi, by rw [mul_neg]; exact (chart M U).neg_mem hda⟩
  | mul a b _ _ ha hb =>
    obtain ⟨d, hd, hn, hi, hda⟩ := ha
    obtain ⟨e, he, hn', hi', heb⟩ := hb
    refine ⟨d * e, U.mul_mem hd he, mul_ne_zero hn hn', ?_, ?_⟩
    · rw [mul_inv_rev]
      exact W.mul_mem hi' hi
    rw [mul_mul_mul_comm]
    exact (chart M U).mul_mem hda heb

/-- Denominators in the original curve chart suffice on both the integral and generic fibers. -/
theorem chart_overlap (L : Subalgebra k F) {U W : Subring E} (hu : U ≤ W)
    (hw : ∀ x ∈ W, ∃ d ∈ U, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U) :
    Overlap (chart L U) (chart (⊤ : Subalgebra k F) U)
      (chart L W) (chart (⊤ : Subalgebra k F) W) := by
  have hU : U ≤ chart L U := fun _ h ↦ Subring.subset_closure (Or.inr h)
  have hW : W ≤ chart L W := fun _ h ↦ Subring.subset_closure (Or.inr h)
  refine ⟨chart_mono le_top le_rfl, chart_mono le_rfl hu, chart_mono le_rfl hu, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, hn, hi, hdx⟩ := chart_clear_overlap L hw x hx
    exact ⟨d, hU hd, hn, hW hi, hdx⟩
  · intro x hx
    obtain ⟨d, hd, hn, hi, hdx⟩ := chart_clear_overlap (⊤ : Subalgebra k F) hw x hx
    exact ⟨d, hU hd, hn, hW hi, hdx⟩

end Derivation.LineFrame
