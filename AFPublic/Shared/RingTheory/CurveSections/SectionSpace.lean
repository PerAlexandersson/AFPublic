/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.CompatibleModules
public import AFPublic.Shared.RingTheory.CurveSections.SectionSpan
public import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Sections on the generic curve -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
  {A C G H : LineFrame E} {B : Subalgebra K F} {U V : Subring E}

/-- The chosen generic pair determines the space of sections on the generic fiber. -/
@[expose] def genericSections (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra F E]
    (G H : LineFrame E) (U V : Subring E) : Set E :=
  ↑(G.frameModule (⊤ : Subalgebra K F) U ⊓ H.frameModule (⊤ : Subalgebra K F) V)

theorem section_generic
    (hg : G.Compatible A (chart (⊤ : Subalgebra K F) U))
    (hh : H.Compatible C (chart (⊤ : Subalgebra K F) V))
    {x : E} (hx : x ∈ A.frameModule B U ⊓ C.frameModule B V) :
    x ∈ genericSections K F G H U V := by
  unfold genericSections
  rw [hg.frame_eq, hh.frame_eq]
  exact ⟨mem_frameModule.mpr fun i ↦ chart_mono le_top le_rfl (mem_frameModule.mp hx.1 i),
    mem_frameModule.mpr fun i ↦ chart_mono le_top le_rfl (mem_frameModule.mp hx.2 i)⟩

/-- A generic section becomes a section over any base chart after multiplication
by a nonzero scalar from that chart. -/
theorem clear_generic (B : Subalgebra K F) [IsFractionRing B F]
    (hg : G.Compatible A (chart (⊤ : Subalgebra K F) U))
    (hh : H.Compatible C (chart (⊤ : Subalgebra K F) V))
    {x : E} (hx : x ∈ genericSections K F G H U V) :
    ∃ b : B, (b : F) ≠ 0 ∧ algebraMap F E (b : F) * x ∈ A.frameModule B U ⊓ C.frameModule B V := by
  unfold genericSections at hx
  rw [hg.frame_eq, hh.frame_eq] at hx
  exact clear_section_pair B hx

end Derivation.LineFrame
