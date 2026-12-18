/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Independent parameters drawn from a finite set -/

public section

namespace ParameterCurve

/-- A finite set contains an algebraically independent subset over which all its elements
are algebraic. -/
theorem exists_finite_parameters (B : Type) {K : Type} [Field B] [Field K] [Algebra B K]
    (S : Set K) (hS : S.Finite) :
    ∃ (s : Set K), s.Finite ∧ s ⊆ S ∧ AlgebraicIndependent B (Subtype.val : s → K) ∧
      ∀ x ∈ S, IsAlgebraic (IntermediateField.adjoin B s) x := by
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid B K).exists_isBasis S (by
    rw [AlgebraicIndependent.matroid_e]
    exact Set.subset_univ S)
  obtain ⟨hi, hsub, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  refine ⟨s, hS.subset hsub, hsub, hi, fun x hx ↦ ?_⟩
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr (halg x hx)

end ParameterCurve
