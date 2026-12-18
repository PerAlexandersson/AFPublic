/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection

/-! # Clearing coefficients in a chart over a valuation ring -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- Enlarging either generating ring enlarges the chart. -/
theorem chart_mono {L M : Subalgebra k F} {U V : Subring E} (hl : L ≤ M) (hu : U ≤ V) :
    chart L U ≤ chart M V := by
  apply Subring.closure_mono
  rintro _ (⟨a, ha, rfl⟩ | h)
  · exact Or.inl ⟨a, hl ha, rfl⟩
  · exact Or.inr (hu h)

/-- Every element of the chart over the field of coefficients admits a denominator
in the valuation ring. -/
theorem chart_fraction (L : Subalgebra k F) (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L)
    (U : Subring E) (x : E) (hx : x ∈ chart (⊤ : Subalgebra k F) U) :
    ∃ d ∈ chart L U, d ≠ 0 ∧ d⁻¹ ∈ chart (⊤ : Subalgebra k F) U ∧ d * x ∈ chart L U := by
  have hmap (a : F) (ha : a ∈ L) : algebraMap F E a ∈ chart L U :=
    Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  have hchart : ∃ d : F, d ∈ L ∧ d ≠ 0 ∧ algebraMap F E d * x ∈ chart L U := by
    change x ∈ Subring.closure _ at hx
    induction hx using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, _, rfl⟩ | hy
      · by_cases ha : a ∈ L
        · refine ⟨1, L.one_mem, one_ne_zero, ?_⟩
          simpa only [map_one, one_mul] using hmap a ha
        · have hn : a ≠ 0 := by
            rintro rfl
            exact ha L.zero_mem
          refine ⟨a⁻¹, (hL a).resolve_left ha, inv_ne_zero hn, ?_⟩
          rw [← map_mul, inv_mul_cancel₀ hn, map_one]
          exact (chart L U).one_mem
      · refine ⟨1, L.one_mem, one_ne_zero, ?_⟩
        rw [map_one, one_mul]
        exact Subring.subset_closure (Or.inr hy)
    | zero =>
      exact ⟨1, L.one_mem, one_ne_zero, by rw [mul_zero]; exact (chart L U).zero_mem⟩
    | one =>
      refine ⟨1, L.one_mem, one_ne_zero, ?_⟩
      rw [map_one, mul_one]
      exact (chart L U).one_mem
    | add a b _ _ ha hb =>
      obtain ⟨d, hd, hd₀, hda⟩ := ha
      obtain ⟨e, he, he₀, heb⟩ := hb
      refine ⟨d * e, L.mul_mem hd he, mul_ne_zero hd₀ he₀, ?_⟩
      rw [map_mul, mul_add]
      refine (chart L U).add_mem ?_ ?_
      · rw [mul_comm (algebraMap F E d), mul_assoc]
        exact (chart L U).mul_mem (hmap e he) hda
      · rw [mul_assoc]
        exact (chart L U).mul_mem (hmap d hd) heb
    | neg a _ ha =>
      obtain ⟨d, hd, hd₀, hda⟩ := ha
      exact ⟨d, hd, hd₀, by rw [mul_neg]; exact (chart L U).neg_mem hda⟩
    | mul a b _ _ ha hb =>
      obtain ⟨d, hd, hd₀, hda⟩ := ha
      obtain ⟨e, he, he₀, heb⟩ := hb
      refine ⟨d * e, L.mul_mem hd he, mul_ne_zero hd₀ he₀, ?_⟩
      rw [map_mul, mul_mul_mul_comm]
      exact (chart L U).mul_mem hda heb
  obtain ⟨d, hd, hd₀, hdx⟩ := hchart
  refine ⟨algebraMap F E d, hmap d hd, ?_, ?_, hdx⟩
  · exact fun hz ↦ hd₀ ((algebraMap F E).injective (hz.trans (map_zero _).symm))
  · rw [← map_inv₀]
    exact Subring.subset_closure (Or.inl ⟨d⁻¹, Algebra.mem_top, rfl⟩)

end Derivation.LineFrame
