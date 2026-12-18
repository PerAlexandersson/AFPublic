/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FiberModule
public import AFPublic.Shared.RingTheory.CurveSections.SectionReduction
import AFPublic.Shared.RingTheory.CurveSections.FrameKernel
import AFPublic.Shared.RingTheory.CurveSections.FrameLift
import AFPublic.Shared.RingTheory.Derivation.EvaluatedProducts

/-! # Specializing sections of a line over an affine curve chart -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {U W : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E} {A G : LineFrame E}

/-- Specializing the matrix of pairings realizes the entire module on the fiber. -/
theorem frame_reduces [IsScalarTower K F E] (hf : EvaluatesAt y f) (hu : U ≤ W)
    (g : A.Compatible A (chart B U.toSubring)) (e : Fin G.n ≃ Fin A.n)
    (S : E → E) (hS : ∀ x, ∀ hx : x ∈ A.frameModule B U.toSubring, ∀ i,
      G.z i * S x = f ⟨_, chart_mono le_rfl hu ((mem_frameModule.mp hx) (e i))⟩)
    (hmat : ∀ i j, G.z i * G.w j = f ⟨_, chart_mono le_rfl hu (g.1 (e i) (e j))⟩) :
    Submodule.Reduces y.toRingHom S (A.frameModule B U.toSubring) (G.fiberModule U) := by
  let I := A.frameModule B U.toSubring
  have ha (x : E) (hx : x ∈ I) (z : E) (hz : z ∈ I) : S (x + z) = S x + S z := by
    apply G.dual_ext
    intro i
    rw [mul_add, hS _ (I.add_mem hx hz), hS _ hx, hS _ hz, ← map_add]
    exact congrArg f (Subtype.ext (mul_add _ _ _))
  have hs (b : B) (x : E) (hx : x ∈ I) : S (b • x) = y b • S x := by
    apply G.dual_ext
    intro i
    rw [hS _ (I.smul_mem b hx), Algebra.smul_def (y b), mul_left_comm (G.z i), hS _ hx,
      ← evaluates_scalar hf, ← map_mul]
    apply congrArg f
    apply Subtype.ext
    change A.z (e i) * (b • x) = algebraMap F E (b : F) * (A.z (e i) * x)
    rw [Subalgebra.smul_def, Algebra.smul_def, mul_left_comm]
  refine ⟨ha, hs, ?_, frame_lift hf hu g e S hS hmat, ?_⟩
  · intro x hx i
    rw [hS x hx]
    exact hf.mem hu (mem_frameModule.mp hx _)
  intro x hx
  refine ⟨frame_kernel hf hu g e S hS x hx, fun hm ↦ ?_⟩
  clear hx
  induction hm using Submodule.smul_induction_on' with
  | smul b hb z hz =>
    rw [hs b z hz, show y b = 0 from RingHom.mem_ker.mp hb, zero_smul]
  | add z hz w hw h₁ h₂ =>
    rw [ha z (Submodule.smul_le_right hz) w (Submodule.smul_le_right hw), h₁, h₂, add_zero]

end Derivation.LineFrame
