/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveSections.PointEvaluation

import AFPublic.Shared.RingTheory.CurveJets.Evaluation

/-! # Evaluation at a fixed point across coefficient charts and first jets -/

public section

namespace Derivation.LineFrame

open ParameterCurve

/-- Evaluation at a fixed point preserves the coefficient field, restricts to each
coefficient chart and commutes with specialization. Every first jet above the point
has this same value coordinate. -/
theorem fixed_point_value {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E] {U : Subalgebra K E}
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (ht : U ≤ T.toSubalgebra)
    (p : U →ₐ[K] K) :
    let C := chart (⊤ : Subalgebra K F) U.toSubring
    ∃ Q : C →+* F,
      (∀ a : F, Q ⟨algebraMap F E a,
        Subring.subset_closure (Or.inl ⟨a, trivial, rfl⟩)⟩ = a) ∧
      ∀ B : Subalgebra K F, ∃ q : chart B U.toSubring →+* B,
        (∀ z : chart B U.toSubring,
          (q z : F) = Q ⟨_, chart_mono le_top le_rfl z.property⟩) ∧
        (∀ b : B,
          q ⟨algebraMap F E (b : F),
            Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩ = b) ∧
        (∀ {W : Subalgebra K E} (hu : U ≤ W) (y : B →ₐ[K] K)
          (f : chart B W.toSubring →+* E)
          (_hf : EvaluatesAt y f) (z : chart B U.toSubring)
          (hz : f ⟨_, chart_mono le_rfl hu z.property⟩ ∈ U), y (q z) = p ⟨_, hz⟩) ∧
        ∀ {p' : U →ₐ[K] DualNumber K} (j : BaseJet F p') (_hp : ∀ u, p u = (p' u).fst)
          (z : chart B U.toSubring),
          (q z : F) = (j.J ⟨_, chart_mono le_top le_rfl z.property⟩).fst := by
  let p₀ : U →ₐ[K] DualNumber K := (TrivSqZeroExt.inlAlgHom K K K).comp p
  obtain ⟨j₀⟩ := BaseJet.exists_jet T hd ht p₀
  let Q := (TrivSqZeroExt.fstHom F F F).toRingHom.comp j₀.J
  refine ⟨Q, fun a ↦ ?_, fun B ↦ ?_⟩
  · exact congrArg TrivSqZeroExt.fst (j₀.scalar a
      ⟨algebraMap F E a, Subring.subset_closure (Or.inl ⟨a, trivial, rfl⟩)⟩ rfl)
  obtain ⟨a, q, ha, hQ, hq, hn⟩ := j₀.evaluation T hd ht B
  refine ⟨q, hQ, hq, ?_, ?_⟩
  · intro W hu y f hf z hz
    exact (hn hu y f hf z hz).trans (ha _)
  · intro p' j hp z
    let Q' := (TrivSqZeroExt.fstHom F F F).toRingHom.comp j.J
    have he : Q = Q' := by
      apply chart_hom_ext (⊤ : Subalgebra K F) (U := U)
      · intro b x hx
        change (j₀.J x).fst = (j.J x).fst
        rw [j₀.scalar (b : F) x hx, j.scalar (b : F) x hx]
      · intro u x hx
        change (j₀.J x).fst = (j.J x).fst
        rw [j₀.curve u x hx, j.curve u x hx]
        exact congrArg (algebraMap K F) (hp u)
    exact (hQ z).trans (RingHom.congr_fun he ⟨_, chart_mono le_top le_rfl z.property⟩)

end Derivation.LineFrame
