/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Countable algebraically closed fields of constants -/

public section

open Cardinal

namespace IntermediateField

/-- A countable subset of an algebraically closed field of characteristic zero belongs to
a countable algebraically closed intermediate field over the rationals. -/
theorem small_constants {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (s : Set K) (hs : s.Countable) :
    ∃ k : IntermediateField ℚ K, Countable k ∧ IsAlgClosed k ∧ s ⊆ k := by
  let F := adjoin ℚ s
  let L := algebraicClosure F K
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have hF : #F ≤ ℵ₀ := (cardinalMk_adjoin_le ℚ s).trans
    (sup_le (sup_le hQ (le_aleph0_iff_set_countable.mpr hs)) le_rfl)
  refine ⟨L.restrictScalars ℚ, ?_, ?_, ?_⟩
  · change Countable L
    exact mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max F L).trans (max_le hF le_rfl))
  · change IsAlgClosed L
    exact IsAlgClosure.isAlgClosed F
  · intro x hx
    have hxF : x ∈ F := subset_adjoin ℚ s hx
    change x ∈ L
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hxF⟩ : F))

end IntermediateField
