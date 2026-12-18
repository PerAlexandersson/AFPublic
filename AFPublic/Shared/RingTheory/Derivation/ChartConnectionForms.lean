/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ConnectionSplitting
public import AFPublic.Shared.RingTheory.Derivation.SpecializedFrame
import Mathlib.Tactic.Choose

/-! # Finite absolute forms controlling specialization on the product -/

public section

namespace Derivation.LineFrame

open KaehlerDifferential

variable {K F E I : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [Finite I]

/-- On finitely many base charts the connection differences are controlled by a
common finite family of regular closed forms. If the summed evaluations vanish,
the specialized sum splits into functions on the two curve charts. -/
theorem chart_connection_forms (A : I → Subalgebra K F) (U V W : Subalgebra K E)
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
      (θ : Fin m → regularClosed K F) (S : Set E),
      S.Finite ∧ S ⊆ W ∧
      (∀ i j, KaehlerDifferential.map K K (A i) F
        (KaehlerDifferential.map ℤ K (A i) (A i) (ω i j)) = (θ j).val) ∧
      ∀ (n : ℕ) (u : Fin n → I) (y : ∀ r, A (u r) →ₐ[K] K),
        ∃ f : ∀ r, chart (A (u r)) W.toSubring →+* E,
          (∀ r, EvaluatesAt (y r) (f r)) ∧
          ∀ (k : Type) [Field k] [Algebra k K] (X : Derivation k K K) (Y : Derivation ℤ E E),
            (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) → (∀ z ∈ S, Y z = 0) →
            (∀ j, (∑ r, pointEvaluation k (y r) (ω (u r) j) X) = 0) →
              ∃ a ∈ U, ∃ b ∈ V, a + b = ∑ r, transitionValue (h (u r)) (f r) Y := by
  choose C _ hc _ hform using fun i ↦
    connection_coordinates (A i) U V W.toSubring hu hv D he
      (fun X hX z hmem ↦ hz X hX z (hw hmem)) (hG i) (hH i) (h i)
  obtain ⟨m, q, hU, hV, hsplit⟩ := connection_splitting U V C
  obtain ⟨S, hs, hsw, hval⟩ := specialized_frame A W T hd hw h C hc
  choose p θ hq hr ht hθ using fun j ↦ hp (q j) (hU j) (hV j)
  refine ⟨m, fun i j ↦ (C i).form (q j), fun j ↦ ⟨θ j, hr j, ht j⟩, S, hs, hsw, ?_, ?_⟩
  · exact fun i j ↦ hform i (q j) (hU j) (hV j) (p j)
      (fun w hmem ↦ hq j w (hw hmem)) (θ j) (hθ j)
  intro n u y
  choose f hf hf' using fun r ↦ hval (u r) (y r)
  refine ⟨f, hf, ?_⟩
  intro k _ _ X Y he' hz' hx
  obtain ⟨a, ha, b, hb, hab⟩ := hsplit k n u y X hx
  exact ⟨a, ha, b, hb, hab.trans (Finset.sum_congr rfl fun r _ ↦ hf' r k X Y he' hz')⟩

end Derivation.LineFrame
