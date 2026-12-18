/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.SpreadChart
public import AFPublic.Shared.RingTheory.Derivation.PrescribedColumn

/-! # Spreading prescribed frame generators by retaining finitely many coefficients -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- The extended frames, their compatibility, and the denominators at the chosen
column generator on a coefficient chart. -/
@[expose] def FrameData (A B : LineFrame E) (l : Fin A.n) (U V W : Subring E)
    (d : E) (x : F) (L : Subalgebra k F) : Prop :=
  x⁻¹ ∈ L ∧ d ∈ chart L U ∧
    ∃ G H : LineFrame E,
      A.Compatible G (chart (⊤ : Subalgebra k F) U) ∧
      B.Compatible H (chart (⊤ : Subalgebra k F) V) ∧
      G.Compatible H (chart L W) ∧ G.Compatible G (chart L U) ∧ H.Compatible H (chart L V) ∧
      (∀ i j, G.z i * A.w j ∈ chart L U) ∧ ∀ i, d * (G.w i / A.w l) ∈ chart L U

/-- The data for a prescribed column generator over a valuation chart already hold
on any coefficient chart retaining a suitable finite list of elements. -/
theorem spread_column {L : Subalgebra k F} {U V W : Subring E}
    (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L) (hu : ChartModel L U W) (hv : ChartModel L V W)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hb : B.Compatible B (chart (⊤ : Subalgebra k F) V))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W))
    (hw : ∀ j, ∃ i, B.w j = A.w i)
    (l : Fin A.n) (hl : A.w l ≠ 0) {d : E} (hd : d ≠ 0)
    (hden : ∀ i, d * (A.w i / A.w l) ∈ chart L U)
    (x : F) (hx : x⁻¹ ∈ L) (hdL : d ∈ chart L U) :
    L.Spreads (FrameData A B l U V W d x) := by
  obtain ⟨G, H, hAG, hBH, hGH, hG, hH, hGA, hGden⟩ :=
    prescribed_column hL hu hv ha hb hab hw l hl hd hden
  have hpairs : L.Spreads (fun M ↦ ∀ i j, G.z i * A.w j ∈ chart M U) :=
    Subalgebra.Spreads.all fun i ↦ Subalgebra.Spreads.all fun j ↦
      Subalgebra.Spreads.chart_mem (hGA i j)
  have hratios : L.Spreads (fun M ↦ ∀ i, d * (G.w i / A.w l) ∈ chart M U) :=
    Subalgebra.Spreads.all fun i ↦ Subalgebra.Spreads.chart_mem (hGden i)
  have hspread := (Subalgebra.Spreads.mem hx).and
    ((Subalgebra.Spreads.chart_mem hdL).and
      ((Subalgebra.Spreads.compatible hGH).and
        ((Subalgebra.Spreads.compatible hG).and
          ((Subalgebra.Spreads.compatible hH).and (hpairs.and hratios)))))
  obtain ⟨S, hS, hSL, hprops⟩ := hspread
  refine ⟨S, hS, hSL, fun M hSM ↦ ?_⟩
  obtain ⟨hxm, hdm, hc, hg, hh, hp, hr⟩ := hprops M hSM
  exact ⟨hxm, hdm, G, H, hAG, hBH, hc, hg, hh, hp, hr⟩

end Derivation.LineFrame
