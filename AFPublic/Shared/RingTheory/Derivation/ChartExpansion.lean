/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection

import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Finite sums in a coefficient extension of a chart -/

public section

namespace Derivation.LineFrame

/-- Every element of the enlarged chart is a finite linear combination of elements of the
constant chart, with coefficients in the prescribed coefficient algebra. -/
theorem chart_expansion {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
    (A : Subalgebra K F) (W : Subring E) {x : E} (hx : x ∈ chart A W) :
    ∃ (I : Type) (_ : Fintype I) (a : I → A) (u : I → W),
      x = ∑ i, algebraMap F E (a i : F) * (u i : E) := by
  have hle : chart A W ≤ (Algebra.adjoin A (W : Set E)).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · exact (Algebra.adjoin A (W : Set E)).algebraMap_mem ⟨a, ha⟩
    · exact Algebra.subset_adjoin h
  have hspan : x ∈ (Algebra.adjoin A (W : Set E)).toSubmodule := hle hx
  rw [Algebra.adjoin_eq_span, show (W : Set E) = (W.toSubmonoid : Set E) from rfl,
    Submonoid.closure_eq] at hspan
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_span_finite_of_mem_span hspan
  obtain ⟨a, ha⟩ := Submodule.mem_span_finset'.mp hxs
  refine ⟨↥s, inferInstance, a, fun i ↦ ⟨i.val, hs i.property⟩, ?_⟩
  calc
    x = ∑ i : s, a i • (i : E) := ha.symm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def (a i) (i : E)

end Derivation.LineFrame
