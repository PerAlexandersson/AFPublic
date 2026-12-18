/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
public import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import Mathlib.Basic.Finite.Sigma
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Choose

/-! # Clearing coefficient denominators in sections on both charts -/

public section

namespace Derivation.LineFrame

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]

private theorem clear_charts {I : Type} [Finite I] (B : Subalgebra K F) [IsFractionRing B F]
    (U : I → Subring E) (x : I → E)
    (h : ∀ i, x i ∈ chart (⊤ : Subalgebra K F) (U i)) :
    ∃ b : B, (b : F) ≠ 0 ∧ ∀ i, algebraMap F E (b : F) * x i ∈ chart B (U i) := by
  choose J hJ a u he using fun i ↦ chart_expansion (⊤ : Subalgebra K F) (U i) (h i)
  let : ∀ i, Fintype (J i) := hJ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B)
    (fun p : Σ i, J i ↦ (a p.1 p.2 : F))
  refine ⟨(b : B), fun hz ↦ nonZeroDivisors.coe_ne_zero b (Subtype.ext hz), ?_⟩
  intro i
  rw [he i, Finset.mul_sum]
  refine (chart B (U i)).sum_mem fun j _ ↦ ?_
  have hc : ((b : B) : F) * (a i j : F) ∈ B := by
    obtain ⟨c, hc⟩ := hb ⟨i, j⟩
    exact (show (c : F) = ((b : B) : F) * (a i j : F) from hc) ▸ c.property
  rw [← mul_assoc, ← map_mul]
  exact (chart B (U i)).mul_mem (Subring.subset_closure (Or.inl ⟨_, hc, rfl⟩))
    (Subring.subset_closure (Or.inr (u i j).property))

/-- One nonzero base coefficient clears all dual coordinates of a section on two charts. -/
theorem clear_section_pair (B : Subalgebra K F) [IsFractionRing B F]
    {A C : LineFrame E} {U V : Subring E} {x : E}
    (h : x ∈ A.frameModule (⊤ : Subalgebra K F) U ⊓ C.frameModule (⊤ : Subalgebra K F) V) :
    ∃ b : B, (b : F) ≠ 0 ∧
      algebraMap F E (b : F) * x ∈ A.frameModule B U ⊓ C.frameModule B V := by
  let W : Fin A.n ⊕ Fin C.n → Subring E := Sum.elim (fun _ ↦ U) (fun _ ↦ V)
  let z : Fin A.n ⊕ Fin C.n → E := Sum.elim (fun i ↦ A.z i * x) (fun j ↦ C.z j * x)
  have hz (i : Fin A.n ⊕ Fin C.n) : z i ∈ chart (⊤ : Subalgebra K F) (W i) := by
    cases i with
    | inl i => exact mem_frameModule.mp h.1 i
    | inr j => exact mem_frameModule.mp h.2 j
  obtain ⟨b, hb, hmem⟩ := clear_charts B W z hz
  refine ⟨b, hb, ⟨mem_frameModule.mpr fun i ↦ ?_, mem_frameModule.mpr fun j ↦ ?_⟩⟩
  · rw [mul_left_comm]
    exact hmem (.inl i)
  · rw [mul_left_comm]
    exact hmem (.inr j)

/-- Extending scalars to the fraction field gives the span of the generic sections. -/
theorem section_span (B : Subalgebra K F) [IsFractionRing B F]
    (A C : LineFrame E) (U V : Subring E) :
    Submodule.span F (↑(A.frameModule B U ⊓ C.frameModule B V) : Set E) =
      Submodule.span F
        (↑(A.frameModule (⊤ : Subalgebra K F) U ⊓
          C.frameModule (⊤ : Subalgebra K F) V) : Set E) := by
  refine le_antisymm (Submodule.span_mono fun x hx ↦
    ⟨mem_frameModule.mpr fun i ↦ chart_mono le_top le_rfl (mem_frameModule.mp hx.1 i),
      mem_frameModule.mpr fun j ↦ chart_mono le_top le_rfl (mem_frameModule.mp hx.2 j)⟩)
    (Submodule.span_le.mpr fun x hx ↦ ?_)
  · obtain ⟨b, hb, hmem⟩ := clear_section_pair B hx
    have hb' : algebraMap F E (b : F) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hb
    have he : (b : F)⁻¹ • (algebraMap F E (b : F) * x) = x := by
      rw [Algebra.smul_def, map_inv₀, inv_mul_cancel_left₀ hb']
    rw [← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

end Derivation.LineFrame
