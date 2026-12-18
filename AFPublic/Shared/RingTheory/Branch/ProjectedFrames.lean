/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import AFPublic.Shared.RingTheory.Derivation.ProjectedForms
import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import Mathlib.Data.Fintype.EquivFin

/-! # Generic frames for the projected forms of a column -/

public section

namespace ParameterCurve

open Derivation Derivation.LineFrame KaehlerDifferential

/-- Reindex the dual columns of the two normalized charts as frames. Their connection
difference realizes the projected forms. -/
theorem HasProjectedForms.frames {k F E I : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Fintype I]
    {T : IntermediateField k E} {t : T} {w : I → E}
    (h : HasProjectedForms (F := F) T t w) :
    let U := ((integralClosure (Algebra.adjoin k {t}) T).restrictScalars k).map T.val
    let V := ((integralClosure (Algebra.adjoin k {t⁻¹}) T).restrictScalars k).map T.val
    ∀ W : Subalgebra k E, U ≤ W → V ≤ W →
      ∃ (A B : LineFrame E) (e : I ≃ Fin A.n) (D : Derivation ℤ F F → Derivation ℤ E E),
        (∀ i, A.w (e i) = w i) ∧ (∀ j, ∃ i, B.w j = A.w i) ∧
        A.Compatible A (chart (⊤ : Subalgebra k F) U.toSubring) ∧
        B.Compatible B (chart (⊤ : Subalgebra k F) V.toSubring) ∧
        A.Compatible B (chart (⊤ : Subalgebra k F) W.toSubring) ∧
        (∀ X ∈ relative k F, ∀ z, D X (algebraMap F E z) = algebraMap F E (X z)) ∧
        (∀ X ∈ relative k F, ∀ z ∈ T, D X z = 0) ∧
        ∀ q : E →ₗ[k] k, (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
          ∃ (p : E →ₗ[F] F) (θ : KaehlerDifferential k F),
            (∀ z ∈ T, p z = algebraMap k F (q z)) ∧ ValuativelyRegular θ ∧ TensorClosed θ ∧
            ∀ X ∈ relative k F,
              kaehlerEval k F θ X = p (B.theta (D X) - A.theta (D X)) := by
  dsimp only [HasProjectedForms] at h
  obtain ⟨a, b, D, ha, hb, hU, hV, he, hz, hp⟩ := h
  dsimp only
  intro W hUW hVW
  let e := Fintype.equivFin I
  let A : LineFrame E :=
    ⟨Fintype.card I, w ∘ e.symm, a ∘ e.symm,
      (e.symm.sum_comp fun i ↦ w i * a i).trans ha⟩
  let B : LineFrame E :=
    ⟨Fintype.card I, w ∘ e.symm, b ∘ e.symm,
      (e.symm.sum_comp fun i ↦ w i * b i).trans hb⟩
  have hAA (i j : Fin A.n) := hU (e.symm i) (e.symm j)
  have hBB (i j : Fin B.n) := hV (e.symm i) (e.symm j)
  refine ⟨A, B, e, D, ?_, fun j ↦ ⟨j, rfl⟩, ⟨hAA, hAA⟩, ⟨hBB, hBB⟩, ?_, he, hz, ?_⟩
  · intro i
    change w (e.symm (e i)) = w i
    rw [e.symm_apply_apply]
  · exact ⟨fun i j ↦ chart_mono le_rfl hUW (hAA i j),
      fun j i ↦ chart_mono le_rfl hVW (hBB j i)⟩
  · intro q hqU hqV
    obtain ⟨p, θ, hpT, hr, hc, hθ⟩ := hp q hqU hqV
    refine ⟨p, θ, hpT, hr, hc, fun X hX ↦ ?_⟩
    have hAθ : A.theta (D X) = ∑ i, a i * D X (w i) :=
      e.symm.sum_comp fun i ↦ a i * D X (w i)
    have hBθ : B.theta (D X) = ∑ i, b i * D X (w i) :=
      e.symm.sum_comp fun i ↦ b i * D X (w i)
    rw [hAθ, hBθ]
    exact hθ X hX

end ParameterCurve
