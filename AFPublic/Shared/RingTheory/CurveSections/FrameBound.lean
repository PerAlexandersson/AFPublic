/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.RingTheory.Finiteness.Basic
import AFPublic.Shared.RingTheory.CurveSections.ChartBound
import AFPublic.Shared.RingTheory.CurveSections.ChartSplit

/-! # A finite bound for sections of compatible frames -/

public section

namespace Derivation.LineFrame

/-- Sections lying in both fractional frame modules are contained in a finite submodule
of the first frame module. -/
theorem frame_bound {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] {U V W : Subalgebra K E} {t : E}
    (h : ParameterCurve.ReciprocalBounds U V W t) (B : Subalgebra K F)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    {A C : LineFrame E} (g : A.Compatible A (chart B U.toSubring))
    (c : A.Compatible C (chart B W.toSubring)) :
    ∃ L : Submodule B E, Module.Finite B L ∧ L ≤ A.frameModule B U.toSubring ∧
      A.frameModule B U.toSubring ⊓ C.frameModule B V.toSubring ≤ L := by
  obtain ⟨n, hn⟩ := h.chart_clear B
    (fun p : Fin A.n × Fin C.n ↦ A.z p.1 * C.w p.2) (fun p ↦ c.1 p.1 p.2)
  obtain ⟨D, hfin, hU, hD⟩ := h.chart_bound_finite B T hd hw n
  let f (i : Fin A.n) := LinearMap.mulLeft B (A.w i)
  let L : Submodule B E := ⨆ i, D.map (f i)
  have hL : L.FG := Submodule.fg_iSup _ fun i ↦
    Submodule.FG.map (f i) (Module.Finite.iff_fg.mp hfin)
  refine ⟨L, Module.Finite.of_fg hL, ?_, ?_⟩
  · refine iSup_le fun i x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    apply mem_frameModule.mpr
    intro j
    change A.z j * (A.w i * a) ∈ chart B U.toSubring
    rw [← mul_assoc]
    exact (chart B U.toSubring).mul_mem (g.1 j i) (hU a ha)
  · intro x hx
    have hcoeff (i : Fin A.n) : A.z i * x ∈ D := by
      apply hD _ (mem_frameModule.mp hx.1 i)
      rw [← C.frame_sum x, Finset.mul_sum, Finset.mul_sum]
      refine (chart B V.toSubring).sum_mem fun j _ ↦ ?_
      rw [← mul_assoc (A.z i), ← mul_assoc (t⁻¹ ^ n)]
      exact (chart B V.toSubring).mul_mem (hn n le_rfl (i, j)) (mem_frameModule.mp hx.2 j)
    rw [← A.frame_sum x]
    refine L.sum_mem fun i _ ↦ ?_
    exact le_iSup (fun i ↦ D.map (f i)) i (Submodule.mem_map_of_mem (hcoeff i))

end Derivation.LineFrame
