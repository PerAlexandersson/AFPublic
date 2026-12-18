/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection
public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
public import AFPublic.Shared.RingTheory.Kaehler.ClosedTensor
import AFPublic.Shared.RingTheory.Derivation.LineCurvature
import AFPublic.Shared.RingTheory.Derivation.ProjectedDifferential
import AFPublic.Shared.RingTheory.Derivation.TensorCriterion
import Mathlib.Tactic

/-! # The differential of a pair of line presentations -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- Lift the projected connection difference from a common overlap
over any coefficient ring on which the two frames agree. -/
theorem exists_differential (U : Subalgebra k F) (W : Subring E)
    (p : E →ₗ[F] F) (hp : ∀ w ∈ W, p w ∈ U)
    (D : Derivation ℤ F F → Derivation ℤ E E)
    (he : ∀ X ∈ relative k F, ∀ a, D X (algebraMap F E a) = algebraMap F E (X a))
    (hz : ∀ X ∈ relative k F, ∀ w ∈ W, D X w = 0)
    {A B : LineFrame E} (hab : A.Compatible B (chart U W)) :
    ∃ ω : KaehlerDifferential k U, ∀ X ∈ relative k F,
      kaehlerEval k F (KaehlerDifferential.map k k U F ω) X =
        p (B.theta (D X) - A.theta (D X)) := by
  choose ω hω using fun j i ↦ exists_projected_differential U W p hp D he hz
    (B.z j * A.w i) (A.z i * B.w j) (hab.2 j i) (hab.1 i j)
  refine ⟨∑ j, ∑ i, ω j i, fun X hx ↦ ?_⟩
  simp only [map_sum, LinearMap.sum_apply, hω _ _ X hx, sub_theta]

/-- The two curvature terms disappear separately under the projection.
This proves closedness without choosing flat connections. -/
theorem differential_closed (U V W : Subring E)
    (p : E →ₗ[F] F) (hu : ∀ u ∈ U, p u = 0) (hv : ∀ v ∈ V, p v = 0)
    (hp : ∀ w ∈ W, ∃ c : k, p w = algebraMap k F c)
    (D : Derivation ℤ F F → Derivation ℤ E E)
    (he : ∀ X ∈ relative k F, ∀ a, D X (algebraMap F E a) = algebraMap F E (X a))
    (hz : ∀ X ∈ relative k F, ∀ w ∈ W, D X w = 0)
    (hb : ∀ X ∈ relative k F, ∀ Y ∈ relative k F, D ⁅X, Y⁆ = ⁅D X, D Y⁆)
    (huw : U ≤ W) (hvw : V ≤ W)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hb' : B.Compatible B (chart (⊤ : Subalgebra k F) V))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W))
    {ω : KaehlerDifferential k F}
    (hω : ∀ X ∈ relative k F, kaehlerEval k F ω X = p (B.theta (D X) - A.theta (D X))) :
    KaehlerDifferential.TensorClosed ω := by
  refine tensorClosed_of_closed fun X hx Y hy ↦ ?_
  have hc := vertical_bracket (⊥ : IntermediateField k F) X hx Y hy
  have hd (T : Subring E) (ht : T ≤ W) (Z : Derivation ℤ F F) (hZ : Z ∈ relative k F) :=
    mem_chart_deriv (k := k) T (he Z hZ) (fun w hw ↦ hz Z hZ w (ht hw))
  have hA := project_zero U p hu
    (curvature_mem A _ ha (D X) (D Y) (hd U huw X hx) (hd U huw Y hy))
  have hB := project_zero V p hv
    (curvature_mem B _ hb' (D X) (D Y) (hd V hvw X hx) (hd V hvw Y hy))
  rw [hω X hx, hω Y hy, hω _ hc, hb X hx Y hy,
    project_deriv W p hp hx (he X hx) (hz X hx) _ (hab.sub_mem (hd W le_rfl Y hy)),
    project_deriv W p hp hy (he Y hy) (hz Y hy) _ (hab.sub_mem (hd W le_rfl X hx))]
  simp only [map_sub] at hA hB ⊢
  linear_combination hB - hA

end Derivation.LineFrame
