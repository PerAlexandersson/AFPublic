/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameReduction
public import AFPublic.Shared.RingTheory.CurveSections.ReductionIntersection
import AFPublic.Shared.RingTheory.CurveSections.DualEvaluation

/-! # Specializing sections on two charts -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {U W : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E} {A G : LineFrame E}
  [IsScalarTower K F E] {V : Subalgebra K E} {C H : LineFrame E}

/-- The two affine reductions agree on the overlap by the cross products.
Their common restriction realizes reduction of the global sections. -/
theorem section_specialization [Module.Projective B (A.frameModule B W.toSubring)]
    (hf : EvaluatesAt y f)
    (hu : U ≤ W) (hv : V ≤ W) (g : A.Compatible A (chart B U.toSubring))
    (k : C.Compatible C (chart B V.toSubring)) (c : A.Compatible C (chart B W.toSubring))
    (e : Fin G.n ≃ Fin A.n) (d : Fin H.n ≃ Fin C.n)
    (hg : ∀ i j, G.z i * G.w j = f ⟨_, chart_mono le_rfl hu (g.1 (e i) (e j))⟩)
    (hk : ∀ i j, H.z i * H.w j = f ⟨_, chart_mono le_rfl hv (k.1 (d i) (d j))⟩)
    (hc : ∀ j i, H.z j * G.w i = f ⟨_, c.2 (d j) (e i)⟩)
    (hs : A.frameModule B U.toSubring ⊔ C.frameModule B V.toSubring =
      A.frameModule B W.toSubring) :
    ∃ S : E → E,
      Submodule.Reduces y.toRingHom S
        (A.frameModule B U.toSubring ⊓ C.frameModule B V.toSubring)
        (G.fiberModule U ⊓ H.fiberModule V) ∧
      ∀ x, ∀ hx : x ∈ A.frameModule B U.toSubring, ∀ i,
        G.z i * S x = f ⟨_, chart_mono le_rfl hu ((mem_frameModule.mp hx) (e i))⟩ := by
  obtain ⟨S, hS⟩ := dual_evaluation f e
  have ga (i j) : A.z i * A.w j ∈ chart B W.toSubring := chart_mono le_rfl hu (g.1 i j)
  have he (x : E) (hx : x ∈ A.frameModule B W.toSubring) (i : Fin G.n) :
      G.z i * S x = f ⟨_, mem_frameModule.mp hx (e i)⟩ :=
    hS x hx _ _ (ga (e i)) (hg i) _
  have hi (x : E) (hx : x ∈ A.frameModule B U.toSubring) (i : Fin G.n) :
      G.z i * S x = f ⟨_, chart_mono le_rfl hu (mem_frameModule.mp hx (e i))⟩ :=
    he x (hs ▸ Submodule.mem_sup_left hx) i
  have hj (x : E) (hx : x ∈ C.frameModule B V.toSubring) (j : Fin H.n) :
      H.z j * S x = f ⟨_, chart_mono le_rfl hv (mem_frameModule.mp hx (d j))⟩ :=
    hS x (hs ▸ Submodule.mem_sup_right hx) _ _ (c.2 (d j)) (hc j) _
  exact ⟨S, Submodule.Reduces.intersection hs (frame_reduces hf hu g e S hi hg)
    (frame_reduces hf hv k d S hj hk) (frame_reduces hf le_rfl ⟨ga, ga⟩ e S he hg), hi⟩

end Derivation.LineFrame
