/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineDifferential
public import AFPublic.Shared.RingTheory.Kaehler.ValuationLift
import Mathlib.Tactic

/-! # Regularity of connection differences via extensions of the two presentations -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- Over the two affine curve opens the extended presentations agree
with the original ones after passing back to the coefficient field. -/
@[expose] def ExtendsAt (U V W : Subring E) (A B : LineFrame E)
    (L : Subalgebra k F) : Prop :=
  ∃ A' B' : LineFrame E,
    A.Compatible A' (chart (⊤ : Subalgebra k F) U) ∧
    B.Compatible B' (chart (⊤ : Subalgebra k F) V) ∧
    A'.Compatible B' (chart L W)

/-- The projected differential is regular at every place to which the
line extends. The local frames need not agree with the original frames. -/
theorem differential_regular (U V W : Subring E)
    (p : E →ₗ[F] F) (hu : ∀ u ∈ U, p u = 0) (hv : ∀ v ∈ V, p v = 0)
    (hp : ∀ w ∈ W, ∃ c : k, p w = algebraMap k F c)
    (D : Derivation ℤ F F → Derivation ℤ E E)
    (he : ∀ X ∈ relative k F, ∀ a, D X (algebraMap F E a) = algebraMap F E (X a))
    (hz : ∀ X ∈ relative k F, ∀ w ∈ W, D X w = 0)
    (huw : U ≤ W) (hvw : V ≤ W)
    {A B : LineFrame E}
    (ht : ∀ L : Subalgebra k F, (∀ a : F, a ∈ L ∨ a⁻¹ ∈ L) → ExtendsAt U V W A B L)
    {ω : KaehlerDifferential k F}
    (hω : ∀ X ∈ relative k F, kaehlerEval k F ω X = p (B.theta (D X) - A.theta (D X))) :
    KaehlerDifferential.ValuativelyRegular ω := by
  intro L hL
  obtain ⟨A', B', hA, hB, hAB⟩ := ht L hL
  have hp' (w : E) (hw : w ∈ W) : p w ∈ L := by
    obtain ⟨c, hc⟩ := hp w hw
    exact hc ▸ L.algebraMap_mem _
  obtain ⟨η, hη⟩ := exists_differential L W p hp' D he hz hAB
  refine ⟨η, sub_eq_zero.mp ?_⟩
  by_contra hn
  obtain ⟨X, hx, hx'⟩ := exists_kaehlerEval_ne_zero hn
  have hd (T : Subring E) (h : T ≤ W) :=
    mem_chart_deriv (k := k) T (he X hx) (fun w hw ↦ hz X hx w (h hw))
  have ha := project_zero U p hu (hA.sub_mem (hd U huw))
  have hb := project_zero V p hv (hB.sub_mem (hd V hvw))
  rw [map_sub] at ha hb
  apply hx'
  rw [map_sub, LinearMap.sub_apply, hη X hx, hω X hx, map_sub, map_sub,
    sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]

/-- A functional on the overlap killing both charts produces a regular
closed form, provided the fractional line extends at every valuation. -/
theorem exists_regular_closed (U V W : Subring E)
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
    (ht : ∀ L : Subalgebra k F, (∀ a : F, a ∈ L ∨ a⁻¹ ∈ L) → ExtendsAt U V W A B L) :
    ∃ ω : KaehlerDifferential k F, KaehlerDifferential.ValuativelyRegular ω ∧
      KaehlerDifferential.TensorClosed ω ∧
      ∀ X ∈ relative k F, kaehlerEval k F ω X = p (B.theta (D X) - A.theta (D X)) := by
  obtain ⟨η, hη⟩ := exists_differential (⊤ : Subalgebra k F) W p (by simp) D he hz hab
  exact ⟨_, differential_regular U V W p hu hv hp D he hz huw hvw ht hη,
    differential_closed U V W p hu hv hp D he hz hb huw hvw ha hb' hab hη, hη⟩

end Derivation.LineFrame
