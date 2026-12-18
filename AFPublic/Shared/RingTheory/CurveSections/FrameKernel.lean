/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FiberModule
public import AFPublic.Shared.RingTheory.CurveSections.ChartReduction

/-! # The kernel of specialization on a line frame -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {W U : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E} {A G : LineFrame E}

/-- A section with zero specialization belongs to the base point ideal times the frame module. -/
theorem frame_kernel [IsScalarTower K F E] (hf : EvaluatesAt y f) (hu : U ≤ W)
    (g : A.Compatible A (chart B U.toSubring)) (e : Fin G.n ≃ Fin A.n) (S : E → E)
    (hS : ∀ x, ∀ hx : x ∈ A.frameModule B U.toSubring, ∀ i,
      G.z i * S x = f ⟨A.z (e i) * x, chart_mono le_rfl hu ((mem_frameModule.mp hx) (e i))⟩)
    (x : E) (hx : x ∈ A.frameModule B U.toSubring) (hz : S x = 0) :
    x ∈ RingHom.ker y.toRingHom • A.frameModule B U.toSubring := by
  let P := Submodule.span B (U : Set E)
  have hcoef (i : Fin A.n) : A.z i * x ∈ RingHom.ker y.toRingHom • P := by
    obtain ⟨j, rfl⟩ := e.surjective i
    have hj := (mem_frameModule.mp hx) (e j)
    let z : chart B W.toSubring := ⟨A.z (e j) * x, chart_mono le_rfl hu hj⟩
    have hzero : f z = 0 := by
      change f ⟨A.z (e j) * x, chart_mono le_rfl hu hj⟩ = 0
      rw [← hS x hx j, hz, mul_zero]
    have hr := chart_reduction_of_le hf hu z hj
    change A.z (e j) * x - f z ∈ RingHom.ker y.toRingHom • P at hr
    rwa [hzero, sub_zero] at hr
  let l (i : Fin A.n) := LinearMap.mulLeft B (A.w i)
  have hl (i : Fin A.n) : P.map (l i) ≤ A.frameModule B U.toSubring := by
    apply Submodule.map_le_iff_le_comap.mpr
    refine Submodule.span_le.mpr ?_
    intro z hzu
    change A.w i * z ∈ A.frameModule B U.toSubring
    apply mem_frameModule.mpr
    intro j
    rw [← mul_assoc]
    exact (chart B U.toSubring).mul_mem (g.1 j i) (Subring.subset_closure (Or.inr hzu))
  rw [← A.frame_sum x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hm := Submodule.mem_map_of_mem (f := l i) (hcoef i)
  rw [Submodule.map_smul''] at hm
  exact smul_mono_right (RingHom.ker y.toRingHom) (hl i) hm

end Derivation.LineFrame
