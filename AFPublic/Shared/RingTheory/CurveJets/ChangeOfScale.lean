/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveJets.Logarithmic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-! # Independence of the logarithmic correction from the chosen scale -/

public section

namespace ParameterCurve.BaseJet

open Derivation.LineFrame

/-- Changing the reference generator and rescaling a section over the coefficient field
leave the logarithmic correction unchanged. -/
theorem correction_eq {K R E : Type} [Field K] [Field R] [Field E]
    [Algebra K R] [Algebra K E] [Algebra R E] {U : Subalgebra K E}
    {p : U →ₐ[K] DualNumber K} (j : BaseJet R p) {s s' u u' : E} {h h' v v' : R}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hv : HasLog j.J (s / u) v) (hv' : HasLog j.J (s' / u') v')
    (hc : HasLog j.J (u' / u) (h - h'))
    (hr : ∃ a : R, a ≠ 0 ∧ s' = algebraMap R E a * s) : h - v = h' - v' := by
  obtain ⟨a, ha, hs⟩ := hr
  let z : chart (⊤ : Subalgebra K R) U.toSubring :=
    ⟨algebraMap R E a, Subring.subset_closure (Or.inl ⟨a, trivial, rfl⟩)⟩
  have hjz : j.J z = ⟨a, 0⟩ := j.scalar a z rfl
  have hscalar : HasLog j.J (algebraMap R E a) 0 := by
    refine ⟨z, 1, ?_, ?_, by simp, by simp [hjz]⟩
    · change algebraMap R E a = algebraMap R E a * 1
      rw [mul_one]
    · rw [hjz]
      exact ha
  have he : s' / u' * (u' / u) = algebraMap R E a * (s / u) := by
    rw [← mul_div_assoc (algebraMap R E a) s u]
    apply (eq_div_iff hu).mpr
    rw [mul_assoc, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu', hs]
  have hcomp := hv'.mul hc
  rw [he] at hcomp
  have hval : v' + (h - h') = v := by
    simpa only [zero_add] using hcomp.unique (hscalar.mul hv)
  rw [← hval]
  abel

end ParameterCurve.BaseJet
