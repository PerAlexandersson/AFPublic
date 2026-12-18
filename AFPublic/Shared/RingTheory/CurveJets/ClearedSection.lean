/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.LiftedJet
public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
import Mathlib.Algebra.BigOperators.Field
import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Denominators of sections and changes of frame at the mark -/

public section

open Derivation.LineFrame

/-- A common denominator for the generators clears every section. -/
theorem Derivation.LineFrame.clear_section {E : Type} [Field E] (G : Derivation.LineFrame E)
    {C : Subring E} {d x s : E} (h : ∀ i, d * (G.w i / x) ∈ C)
    (hs : ∀ i, G.z i * s ∈ C) : d * (s / x) ∈ C := by
  have he : d * (s / x) = ∑ i, d * (G.w i / x) * (G.z i * s) := by
    conv_lhs => rw [← G.frame_sum s, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he]
  exact C.sum_mem fun i _ ↦ C.mul_mem (h i) (hs i)

namespace ParameterCurve.MarkedFrames

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}

/-- On every selected chart the jet computes the change from its generator
to any other nonzero column entry. -/
theorem generator_log
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (i l : I) (hi : w i ≠ 0) (hl : w l ≠ 0)
    {L : Subalgebra K F} (hg : M.Good l L) :
    HasLog j.J ((M.u i : E) / (M.u l : E)) (Z (w i) / w i - Z (w l) / w l) := by
  obtain ⟨d, hd, _, hd', G, _, _, _, _, _, _, hz, hw⟩ := hg
  have ha := G.clear_section hw (fun r ↦ hz r (M.e i))
  rw [M.column, M.column] at ha
  exact M.lifted_jet hj i l hi hl d hd (chart_mono le_top le_rfl hd')
    (chart_mono le_top le_rfl ha)

end ParameterCurve.MarkedFrames

namespace ParameterCurve.MovingFrames

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}

theorem generator_log
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (i l : I) (hi : w i ≠ 0) (hl : w l ≠ 0)
    {L : Subalgebra K F} (hg : M.Good l L) :
    HasLog j.J ((M.u i : E) / (M.u l : E)) (Z (w i) / w i - Z (w l) / w l) :=
  M.marked.generator_log hj i l hi hl hg

end ParameterCurve.MovingFrames
