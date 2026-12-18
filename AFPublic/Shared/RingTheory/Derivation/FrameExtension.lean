/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartModel
public import AFPublic.Shared.RingTheory.Derivation.FrameContraction
public import AFPublic.Shared.RingTheory.Derivation.LineRegular
import AFPublic.Shared.RingTheory.Derivation.ChartOverlap
import AFPublic.Shared.RingTheory.Derivation.FrameScaling
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Extending the two presentations of a line over a valuation ring -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- On one chart we need finite generation over the constants, a localization describing
the overlap, and principal ideals comparable at each point of the fibers. -/
structure ChartModel (L : Subalgebra k F) (U W : Subring E) : Prop where
  finite : ∃ s : Finset E,
    U ≤ Subring.closure ((algebraMap F E '' Set.range (algebraMap k F)) ∪ (s : Set E)) ∧
      (s : Set E) ⊆ U
  incl : U ≤ W
  clear : ∀ x ∈ W, ∃ d ∈ U, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U
  fibers : letI := chartAlgebra L U; ComparableFibers L (chart L U)

variable {L : Subalgebra k F} {U V W : Subring E}

theorem ChartModel.contract (h : ChartModel L U W) (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L)
    (A : LineFrame E) (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hw : ∀ i, A.w i ∈ chart (⊤ : Subalgebra k F) U) :
    ∃ B, A.Contracts B (chart L U) (chart (⊤ : Subalgebra k F) U) := by
  let R : ValuationSubring F := ⟨L.toSubring, hL⟩
  let : ValuationRing L := inferInstanceAs (ValuationRing R)
  let : Algebra L (chart L U) := chartAlgebra L U
  let : Algebra.FiniteType L (chart L U) := chart_finiteType L U h.finite
  exact exists_contraction L h.fibers (chart_mono le_top le_rfl) (chart_units L U)
    (chart_fraction L hL U) ha hw

/-- Two affine curve charts suffice to extend any fractional line presentation.
No assumption of discrete value group or of finite type on the valuation ring is needed. -/
theorem extendsAt_of_chartModels (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L)
    (hu : ChartModel L U W) (hv : ChartModel L V W)
    (hf : ∀ x : E, ∃ d ∈ chart (⊤ : Subalgebra k F) W,
      d ≠ 0 ∧ d * x ∈ chart (⊤ : Subalgebra k F) W)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hb : B.Compatible B (chart (⊤ : Subalgebra k F) V))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W)) :
    ExtendsAt U V W A B L :=
  extend_of_overlap (chart_overlap L hu.incl hu.clear) (chart_overlap L hv.incl hv.clear)
    (chart_mono le_top le_rfl) hf (hu.contract hL) (hv.contract hL) ha hb hab

end Derivation.LineFrame
