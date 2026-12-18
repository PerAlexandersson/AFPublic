/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveSections.PointEvaluation

/-! # The value coordinate of a base jet on a coefficient chart -/

public section

namespace ParameterCurve.BaseJet

open Derivation.LineFrame

/-- The value coordinate of the generic jet restricts to evaluation on the coefficient
chart and commutes with specialization of that chart. -/
theorem evaluation {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] {U : Subalgebra K E} {p : U →ₐ[K] DualNumber K}
    (j : BaseJet R p) (T : IntermediateField K E) (hd : T.LinearDisjoint R)
    (ht : U ≤ T.toSubalgebra) (B : Subalgebra K R) :
    ∃ (a : U →ₐ[K] K) (q : chart B U.toSubring →+* B),
      (∀ u, a u = (p u).fst) ∧
      (∀ z : chart B U.toSubring,
        (q z : R) = (j.J ⟨_, chart_mono le_top le_rfl z.property⟩).fst) ∧
      (∀ b : B,
        q ⟨algebraMap R E (b : R),
          Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩ = b) ∧
      ∀ {W : Subalgebra K E} (hu : U ≤ W) (y : B →ₐ[K] K) (f : chart B W.toSubring →+* E)
        (_hf : EvaluatesAt y f) (z : chart B U.toSubring)
        (hz : f ⟨_, chart_mono le_rfl hu z.property⟩ ∈ U), y (q z) = a ⟨_, hz⟩ := by
  let a := (TrivSqZeroExt.fstHom K K K).comp p
  obtain ⟨q, hq⟩ := point_evaluation_expansion B T hd ht a
  let i : chart B U.toSubring →+* chart (⊤ : Subalgebra K R) U.toSubring :=
    Subring.inclusion (chart_mono le_top le_rfl)
  let r : chart B U.toSubring →+* R :=
    (TrivSqZeroExt.fstHom R R R).toRingHom.comp (j.J.comp i)
  have he : B.val.toRingHom.comp q = r := by
    apply chart_hom_ext B
    · intro b z hz
      have hb : (z : E) = ∑ _ : Unit, algebraMap R E (b : R) * ((1 : U) : E) := by
        simpa using hz
      have hqb : q z = b := by simpa using hq Unit (fun _ ↦ b) (fun _ ↦ 1) z hb
      change (q z : R) = (j.J (i z)).fst
      exact (congrArg Subtype.val hqb).trans
        (congrArg TrivSqZeroExt.fst (j.scalar (b : R) (i z) hz)).symm
    · intro u z hz
      have hu : (z : E) = ∑ _ : Unit, algebraMap R E ((1 : B) : R) * (u : E) := by
        simpa using hz
      have hqu : q z = algebraMap K B (a u) := by
        simpa using hq Unit (fun _ ↦ 1) (fun _ ↦ u) z hu
      change (q z : R) = (j.J (i z)).fst
      exact (congrArg Subtype.val hqu).trans
        (congrArg TrivSqZeroExt.fst (j.curve u (i z) hz)).symm
  have hval (z : chart B U.toSubring) : (q z : R) = (j.J (i z)).fst := RingHom.congr_fun he z
  refine ⟨a, q, fun _ ↦ rfl, hval, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    exact (hval _).trans (congrArg TrivSqZeroExt.fst (j.scalar (b : R) _ rfl))
  · intro W hu y f hf z hz
    exact point_evaluation_commutes a q hq hu y f hf z hz

end ParameterCurve.BaseJet
