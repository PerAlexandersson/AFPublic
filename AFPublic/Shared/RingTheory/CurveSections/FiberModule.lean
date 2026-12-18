/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # The fractional module of a specialized line -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Dual generators describe the specialized sections in the ambient field. -/
@[expose] def fiberModule (G : LineFrame E) (U : Subalgebra K E) : Submodule K E where
  carrier := {x | ∀ i, G.z i * x ∈ U}
  zero_mem' := fun i ↦ by rw [mul_zero]; exact U.zero_mem
  add_mem' := fun hx hy i ↦ by rw [mul_add]; exact U.add_mem (hx i) (hy i)
  smul_mem' := fun b x hx i ↦ by
    rw [Algebra.smul_def, mul_left_comm]
    exact U.mul_mem (U.algebraMap_mem _) (hx i)

theorem mem_fiberModule {G : LineFrame E} {U : Subalgebra K E} {x : E} :
    x ∈ G.fiberModule U ↔ ∀ i, G.z i * x ∈ U := Iff.rfl

theorem dual_ext (G : LineFrame E) {x y : E} (h : ∀ i, G.z i * x = G.z i * y) : x = y := by
  calc
    x = ∑ i, G.w i * (G.z i * x) := (G.frame_sum x).symm
    _ = ∑ i, G.w i * (G.z i * y) := Finset.sum_congr rfl fun i _ ↦ congrArg _ (h i)
    _ = y := G.frame_sum y

end Derivation.LineFrame
