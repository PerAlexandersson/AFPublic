/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.ChartReduction
public import AFPublic.Shared.RingTheory.CurveSections.FiberModule

/-! # Lifting sections from a specialized affine chart -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {U W : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E} {A G : LineFrame E}

/-- A section of a specialized affine chart lifts along specialization of the frame. -/
theorem frame_lift (hf : EvaluatesAt y f) (hu : U ≤ W)
    (g : A.Compatible A (chart B U.toSubring)) (e : Fin G.n ≃ Fin A.n) (S : E → E)
    (hS : ∀ x, ∀ hx : x ∈ A.frameModule B U.toSubring, ∀ i,
      G.z i * S x = f ⟨_, chart_mono le_rfl hu ((mem_frameModule.mp hx) (e i))⟩)
    (hmat : ∀ i j, G.z i * G.w j = f ⟨_, chart_mono le_rfl hu (g.1 (e i) (e j))⟩) :
    ∀ z ∈ G.fiberModule U, ∃ x ∈ A.frameModule B U.toSubring, S x = z := by
  intro z hz
  have hzU (j : Fin G.n) : G.z j * z ∈ U := mem_fiberModule.mp hz j
  let x := ∑ j, A.w (e j) * (G.z j * z)
  have hx : x ∈ A.frameModule B U.toSubring := by
    apply mem_frameModule.mpr
    intro i
    unfold x
    rw [Finset.mul_sum]
    exact (chart B U.toSubring).sum_mem fun j _ ↦ by
      rw [← mul_assoc]
      exact (chart B U.toSubring).mul_mem (g.1 i (e j))
        (Subring.subset_closure (Or.inr (hzU j)))
  refine ⟨x, hx, G.dual_ext fun i ↦ ?_⟩
  let p (j : Fin G.n) : chart B W.toSubring := ⟨_, chart_mono le_rfl hu (g.1 (e i) (e j))⟩
  let q (j : Fin G.n) : chart B W.toSubring :=
    ⟨_, Subring.subset_closure (Or.inr (hu (hzU j)))⟩
  have hsum : (⟨_, chart_mono le_rfl hu (mem_frameModule.mp hx (e i))⟩ : chart B W.toSubring) =
      ∑ j, p j * q j := by
    apply Subtype.ext
    change A.z (e i) * x = (chart B W.toSubring).subtype (∑ j, p j * q j)
    unfold x
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc (A.z (e i)) (A.w (e j)) (G.z j * z)).symm
  have hp (j : Fin G.n) : f (p j) = G.z i * G.w j := (hmat i j).symm
  have hq (j : Fin G.n) : f (q j) = G.z j * z := evaluates_constant hf _ (hu (hzU j))
  rw [hS x hx i, hsum, map_sum]
  simp_rw [map_mul, hp, hq, mul_assoc (G.z i)]
  rw [← Finset.mul_sum, G.frame_sum]

end Derivation.LineFrame
