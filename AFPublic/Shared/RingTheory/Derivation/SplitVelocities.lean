/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartConnectionForms
import AFPublic.Shared.RingTheory.Derivation.LiftFixing
import AFPublic.Shared.RingTheory.Derivation.StableEvaluation

/-! # Lifting coefficient velocities to the marked curve -/

public section

namespace Derivation.LineFrame

open KaehlerDifferential

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- On the marked curve the lift preserves the two affine rings, fixes the
parameter and commutes with evaluation at the marked point. -/
structure CurveVelocity (U V : Subalgebra K E) (p : U →ₐ[K] K) (t : E)
    {k : Type} [Field k] [Algebra k K] (X : Derivation k K K) (Y : Derivation ℤ E E) : Prop where
  scalars : ∀ z, Y (algebraMap K E z) = algebraMap K E (X z)
  parameter : Y t = 0
  first : ∀ z ∈ U, Y z ∈ U
  second : ∀ z ∈ V, Y z ∈ V
  marked : ∀ z : U, p ⟨Y (z : E), first _ z.property⟩ = X (p z)

/-- The same finite set of constants works for all velocities and all products. -/
theorem curve_velocity (U V : Subalgebra K E) (hU : U.FG) (hV : V.FG)
    (p : U →ₐ[K] K) (t : E) (S : Set E) (hs : S.Finite) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [CharZero k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) → ∀ X : Derivation k K K,
        ∃ Y : Derivation ℤ E E, CurveVelocity U V p t X Y ∧ ∀ z ∈ S, Y z = 0 := by
  obtain ⟨A, c, ha, _, hc, h₁⟩ := stable_evaluation U hU p
  obtain ⟨B, hb, _, h₂⟩ := stable_algebra V hV
  obtain ⟨s, hfin, hl⟩ := lift_fixing K (insert t (S ∪ (A ∪ B)))
    ((hs.union (ha.union hb)).insert t)
  refine ⟨s ∪ c, hfin.union hc, ?_⟩
  intro k _ _ _ hk X
  obtain ⟨Y, he, hz⟩ := hl k (fun _ h ↦ hk (.inl h)) X
  have h₃ := h₁ k X Y he (fun z h ↦ hz z (.inr (.inr (.inl h)))) (by
    intro z h
    obtain ⟨a, rfl⟩ := hk (.inr h)
    exact X.map_algebraMap a)
  have h₄ (z : E) (h : z ∈ U) : Y z ∈ U := by
    obtain ⟨v, hv, _⟩ := h₃ ⟨z, h⟩
    exact hv ▸ v.property
  refine ⟨Y, ⟨he, hz t (.inl rfl), h₄, h₂ k X Y he (fun z h ↦ hz z (.inr (.inr (.inr h)))),
    ?_⟩, fun z h ↦ hz z (.inr (.inl h))⟩
  intro z
  obtain ⟨v, hv, hp⟩ := h₃ z
  exact (congrArg p (Subtype.ext hv.symm)).trans hp

variable {F I : Type} [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E] [Finite I]

/-- At every product point each velocity annihilating the summed equations
lifts to the marked curve with a splitting of the connection difference.
The finite list of constants can be fixed before choosing the points. -/
theorem split_velocities (A : I → Subalgebra K F) (U V W : Subalgebra K E)
    (hU : U.FG) (hV : V.FG) (p : U →ₐ[K] K) (t : E)
    (hu : U ≤ W) (hv : V ≤ W)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    (D : Derivation ℤ F F → Derivation ℤ E E)
    (he : ∀ X ∈ relative K F, ∀ z, D X (algebraMap F E z) = algebraMap F E (X z))
    (hz : ∀ X ∈ relative K F, ∀ z ∈ T, D X z = 0)
    {G H : LineFrame E} {G' H' : I → LineFrame E}
    (hG : ∀ i, G.Compatible (G' i) (chart (⊤ : Subalgebra K F) U.toSubring))
    (hH : ∀ i, H.Compatible (H' i) (chart (⊤ : Subalgebra K F) V.toSubring))
    (h : ∀ i, (G' i).Compatible (H' i) (chart (A i) W.toSubring))
    (hp : ∀ q : E →ₗ[K] K, (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
      ∃ (p : E →ₗ[F] F) (θ : KaehlerDifferential K F),
        (∀ z ∈ T, p z = algebraMap K F (q z)) ∧ ValuativelyRegular θ ∧ TensorClosed θ ∧
        ∀ X ∈ relative K F, kaehlerEval K F θ X = p (H.theta (D X) - G.theta (D X))) :
    ∃ (m : ℕ) (ω : ∀ i, Fin m → KaehlerDifferential ℤ (A i))
      (θ : Fin m → regularClosed K F) (s : Set K),
      s.Finite ∧
      (∀ i j, KaehlerDifferential.map K K (A i) F
        (KaehlerDifferential.map ℤ K (A i) (A i) (ω i j)) = (θ j).val) ∧
      ∀ (k : Type) [Field k] [CharZero k] [Algebra k K], s ⊆ Set.range (algebraMap k K) →
      ∀ (n : ℕ) (u : Fin n → I) (y : ∀ r, A (u r) →ₐ[K] K),
        ∃ f : ∀ r, chart (A (u r)) W.toSubring →+* E,
          (∀ r, EvaluatesAt (y r) (f r)) ∧
          ∀ X : Derivation k K K,
            (∀ j, (∑ r, pointEvaluation k (y r) (ω (u r) j) X) = 0) →
              ∃ Y : Derivation ℤ E E, CurveVelocity U V p t X Y ∧
                ∃ a ∈ U, ∃ b ∈ V, a + b = ∑ r, transitionValue (h (u r)) (f r) Y := by
  obtain ⟨m, ω, θ, S, hs, _, hω, hsplit⟩ :=
    chart_connection_forms A U V W hu hv T hd hw D he hz hG hH h hp
  obtain ⟨s, hfin, hl⟩ := curve_velocity U V hU hV p t S hs
  refine ⟨m, ω, θ, s, hfin, hω, ?_⟩
  intro k _ _ _ hk n u y
  obtain ⟨f, hf, hv'⟩ := hsplit n u y
  refine ⟨f, hf, fun X hx ↦ ?_⟩
  obtain ⟨Y, hY, hYS⟩ := hl k hk X
  exact ⟨Y, hY, hv' k X Y hY.scalars hYS hx⟩

end Derivation.LineFrame
