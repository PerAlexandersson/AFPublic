/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Independence of the fractional module from its presentation -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
  {A C : LineFrame E} {B L : Subalgebra K F} {U : Subring E}

theorem Compatible.enlarge (h : A.Compatible C (chart B U)) (hl : B ≤ L) :
    A.Compatible C (chart L U) :=
  ⟨fun i j ↦ chart_mono hl le_rfl (h.1 i j), fun j i ↦ chart_mono hl le_rfl (h.2 j i)⟩

/-- Compatible presentations give the same module of sections. -/
theorem Compatible.frame_eq (h : A.Compatible C (chart B U)) :
    A.frameModule B U = C.frameModule B U := by
  have aux {G H : LineFrame E} (g : G.Compatible H (chart B U)) :
      G.frameModule B U ≤ H.frameModule B U := by
    intro x hx
    apply mem_frameModule.mpr
    intro j
    rw [← G.frame_sum x, Finset.mul_sum]
    exact (chart B U).sum_mem fun i _ ↦ by
      rw [← mul_assoc]
      exact (chart B U).mul_mem (g.2 j i) (mem_frameModule.mp hx i)
  exact le_antisymm (aux h) (aux ⟨h.2, h.1⟩)

/-- Scaling both presentations by the same function preserves compatibility. -/
theorem Compatible.scale_both (h : A.Compatible C U) {r : E} (hr : r ≠ 0) :
    (A.scale r hr).Compatible (C.scale r hr) U := by
  have h₁ : r⁻¹ * r ∈ U := by rw [inv_mul_cancel₀ hr]; exact U.one_mem
  exact h.scale hr hr h₁ h₁

end Derivation.LineFrame
