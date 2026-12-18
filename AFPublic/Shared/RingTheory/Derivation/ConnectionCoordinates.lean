/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
public import AFPublic.Shared.RingTheory.Kaehler.RegularClosed

/-! # The common generic image of the projected connection forms -/

public section

namespace Derivation.LineFrame

open KaehlerDifferential

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E]

/-- Lift the difference for the chart frames and identify its projected generic
image with that of the initial frames. The comparison terms on each affine
open disappear under every projection killing the two opens. -/
theorem connection_coordinates (A : Subalgebra K F) (U V : Subalgebra K E) (W : Subring E)
    (hu : U.toSubring ≤ W) (hv : V.toSubring ≤ W)
    (D : Derivation ℤ F F → Derivation ℤ E E)
    (he : ∀ X ∈ relative K F, ∀ z, D X (algebraMap F E z) = algebraMap F E (X z))
    (hz : ∀ X ∈ relative K F, ∀ z ∈ W, D X z = 0)
    {G H G' H' : LineFrame E}
    (hG : G.Compatible G' (chart (⊤ : Subalgebra K F) U.toSubring))
    (hH : H.Compatible H' (chart (⊤ : Subalgebra K F) V.toSubring))
    (h : G'.Compatible H' (chart A W)) :
    ∃ C : ConnectionTerms A E, (∀ i, C.w i ∈ W) ∧ IsFrameExpansion A W h C ∧
      (∀ X ∈ relative K F, C.genericValue X = H'.theta (D X) - G'.theta (D X)) ∧
      ∀ (q : E →ₗ[K] K), (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
        ∀ (p : E →ₗ[F] F), (∀ w ∈ W, p w = algebraMap K F (q w)) →
        ∀ (θ : KaehlerDifferential K F), (∀ X ∈ relative K F,
          kaehlerEval K F θ X = p (H.theta (D X) - G.theta (D X))) →
          KaehlerDifferential.map K K A F (KaehlerDifferential.map ℤ K A A (C.form q)) = θ := by
  obtain ⟨C, hC, hsp, hgen⟩ := frame_expansion A W h
  have hc (X) (hx : X ∈ relative K F) := hgen X (D X) (he X hx) (hz X hx)
  refine ⟨C, hC, hsp, hc, ?_⟩
  intro q hU hV p hp θ hθ
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨X, hx, hX⟩ := exists_kaehlerEval_ne_zero hn
  have hd (T : Subalgebra K E) (ht : T.toSubring ≤ W) :=
    mem_chart_deriv (k := K) T.toSubring (he X hx) (fun w hw ↦ hz X hx w (ht hw))
  have h₁ := project_zero U.toSubring p
    (fun u hmem ↦ (hp u (hu hmem)).trans (by rw [hU u hmem, map_zero]))
    (hG.sub_mem (hd U hu))
  have h₂ := project_zero V.toSubring p
    (fun v hmem ↦ (hp v (hv hmem)).trans (by rw [hV v hmem, map_zero]))
    (hH.sub_mem (hd V hv))
  rw [map_sub] at h₁ h₂
  apply hX
  rw [map_sub, LinearMap.sub_apply, C.generic_form q p (fun i ↦ hp _ (hC i)) X hx,
    hθ X hx, hc X hx, map_sub, map_sub, sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, sub_self]

end Derivation.LineFrame
