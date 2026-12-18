/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import AFPublic.Shared.RingTheory.Derivation.FrameSpecialization

/-! # Specializing two presentations at a base point -/

public section

namespace Derivation.LineFrame

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {L : Subalgebra K F} {U V W : Subalgebra K E}
  {y : L →ₐ[K] K} {f : chart L W.toSubring →+* E}

/-- Evaluation on the overlap restricts to either of the affine opens. -/
theorem EvaluatesAt.mem (hf : EvaluatesAt y f) (hu : U ≤ W)
    {z : chart L W.toSubring} (hz : (z : E) ∈ chart L U.toSubring) : f z ∈ U := by
  obtain ⟨I, _, a, u, he⟩ := chart_expansion L _ hz
  let v (i : I) : W.toSubring := ⟨u i, hu (u i).property⟩
  rw [hf I a v z he]
  exact U.sum_mem fun i _ ↦ U.mul_mem (U.algebraMap_mem _) (u i).property

/-- After specialization the two frames pair over their respective rings.
We retain all four matrices of products for comparison with the section spaces. -/
theorem evaluated_products (hf : EvaluatesAt y f) (hu : U ≤ W) (hv : V ≤ W)
    {G H : LineFrame E} (g : G.Compatible G (chart L U.toSubring))
    (h : H.Compatible H (chart L V.toSubring)) (c : G.Compatible H (chart L W.toSubring)) :
    ∃ (A B : LineFrame E) (e : Fin A.n ≃ Fin G.n) (d : Fin B.n ≃ Fin H.n),
      A.Compatible A U.toSubring ∧ B.Compatible B V.toSubring ∧ A.Compatible B W.toSubring ∧
      (∀ i j, A.z i * A.w j = f ⟨_, chart_mono le_rfl hu (g.1 (e i) (e j))⟩) ∧
      (∀ i j, B.z i * B.w j = f ⟨_, chart_mono le_rfl hv (h.1 (d i) (d j))⟩) ∧
      (∀ i j, A.z i * B.w j = f ⟨_, c.1 (e i) (d j)⟩) ∧
      (∀ j i, B.z j * A.w i = f ⟨_, c.2 (d j) (e i)⟩) ∧
      ∀ Y : Derivation ℤ E E, B.theta Y - A.theta Y = transitionValue c f Y := by
  have g' (i j) : G.z i * G.w j ∈ chart L W.toSubring := chart_mono le_rfl hu (g.1 i j)
  have h' (i j) : H.z i * H.w j ∈ chart L W.toSubring := chart_mono le_rfl hv (h.1 i j)
  obtain ⟨A, B, e, d, aa, bb, ab, ba⟩ :=
    frame_specialization (G := G) (H := H) ⟨g', g'⟩ ⟨h', h'⟩ c f
  have ha (i j) : A.z i * A.w j ∈ U := by
    rw [aa]
    exact hf.mem hu (g.1 _ _)
  have hb (i j) : B.z i * B.w j ∈ V := by
    rw [bb]
    exact hf.mem hv (h.1 _ _)
  refine ⟨A, B, e, d, ⟨ha, ha⟩, ⟨hb, hb⟩, ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩, aa, bb, ab, ba,
    fun Y ↦ ?_⟩
  · rw [ab]
    exact hf.mem le_rfl (c.1 _ _)
  · rw [ba]
    exact hf.mem le_rfl (c.2 _ _)
  rw [sub_theta]
  unfold transitionValue
  refine Fintype.sum_equiv d _ _ fun j ↦ Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [ab, ba]

end Derivation.LineFrame
