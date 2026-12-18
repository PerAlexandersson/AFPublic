/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection
public import AFPublic.Shared.RingTheory.Derivation.FrameScaling

/-! # The fractional module of a line frame on an affine chart -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]

/-- Test membership in the fractional module by the dual generators. -/
@[expose] def frameModule (A : LineFrame E) (B : Subalgebra K F) (U : Subring E) :
    Submodule B E where
  carrier := {x | ∀ i, A.z i * x ∈ chart B U}
  zero_mem' := fun i ↦ by rw [mul_zero]; exact (chart B U).zero_mem
  add_mem' := fun hx hy i ↦ by rw [mul_add]; exact (chart B U).add_mem (hx i) (hy i)
  smul_mem' := fun b x hx i ↦ by
    rw [Subalgebra.smul_def, Algebra.smul_def, mul_left_comm]
    exact (chart B U).mul_mem (Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)) (hx i)

theorem mem_frameModule {A : LineFrame E} {B : Subalgebra K F} {U : Subring E} {x : E} :
    x ∈ A.frameModule B U ↔ ∀ i, A.z i * x ∈ chart B U := Iff.rfl

theorem frame_sum (A : LineFrame E) (x : E) : (∑ i, A.w i * (A.z i * x)) = x := by
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, A.unit, one_mul]

end Derivation.LineFrame
