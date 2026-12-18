/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.PrescribedScale
public import AFPublic.Shared.RingTheory.Derivation.FrameExtension
import AFPublic.Shared.RingTheory.Derivation.ChartOverlap

/-! # Preserving a chosen column generator near a marked branch -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  {L : Subalgebra k F} {U V W : Subring E}

/-- If the column ratios have a common denominator on the first chart,
the same denominator works for the extended generators. Inverting it
makes the selected entry a generator of the extended line. -/
theorem prescribed_column (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L)
    (hu : ChartModel L U W) (hv : ChartModel L V W)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hb : B.Compatible B (chart (⊤ : Subalgebra k F) V))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W))
    (hw : ∀ j, ∃ i, B.w j = A.w i)
    (l : Fin A.n) (hl : A.w l ≠ 0) {d : E} (hd : d ≠ 0)
    (hden : ∀ i, d * (A.w i / A.w l) ∈ chart L U) :
    ∃ G H : LineFrame E,
      A.Compatible G (chart (⊤ : Subalgebra k F) U) ∧
      B.Compatible H (chart (⊤ : Subalgebra k F) V) ∧
      G.Compatible H (chart L W) ∧ G.Compatible G (chart L U) ∧ H.Compatible H (chart L V) ∧
      (∀ i j, G.z i * A.w j ∈ chart L U) ∧ ∀ i, d * (G.w i / A.w l) ∈ chart L U := by
  let c := d / A.w l
  have hc : c ≠ 0 := div_ne_zero hd hl
  have he (z : E) : c * z = d * (z / A.w l) := by
    unfold c
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (A.w l)⁻¹]
  have hA (i) : c * A.w i ∈ chart L U := by rw [he]; exact hden i
  have hB (j) : c * B.w j ∈ chart (⊤ : Subalgebra k F) W := by
    obtain ⟨i, hi⟩ := hw j
    rw [hi]
    exact chart_mono le_top hu.incl (hA i)
  obtain ⟨G, H, hg, hh, hgh, gg, hhh, hz, hgen⟩ :=
    extend_prescribed (chart_overlap L hu.incl hu.clear) (chart_overlap L hv.incl hv.clear)
      (chart_mono le_top le_rfl) (hu.contract hL) (hv.contract hL) ha hb hab hc hA hB
  refine ⟨G, H, hg, hh, hgh, gg, hhh, hz, fun i ↦ ?_⟩
  rw [← he]
  exact hgen i

end Derivation.LineFrame
