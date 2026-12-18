/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
import AFPublic.Shared.RingTheory.Derivation.ChartDirections
import Mathlib.Algebra.CharP.Algebra

/-! # Tangents to one-parameter subfields of the coefficient field -/

public section

namespace Derivation

/-- Differentiate on the curve field first and extend to the coefficient field.
The resulting derivation preserves the original curve field. -/
theorem parameter_tangent {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (T : IntermediateField k K) {t : K} (ht : t ∈ T) (ht' : Transcendental k t) :
    ∃ Y : Derivation ℤ K K, Y ∈ relative k K ∧ Y t = 1 ∧ ∀ z ∈ T, Y z ∈ T := by
  obtain ⟨Y, hY, hp⟩ := exists_tangent_preserving T ht ht'
  exact ⟨Y.restrictScalars ℤ, (mem_relative _).mpr Y.map_algebraMap, hY, hp⟩

/-- An expansion on coordinate directions holds at every element algebraic over
the coordinates, even if the full coefficient field has infinite transcendence degree. -/
theorem parameter_expansion {B K : Type} [Field B] [CharZero B] [Field K] [Algebra B K]
    (s : Set K) [Fintype s] (Y : s → Derivation ℤ K K)
    (hy : ∀ i, Y i ∈ relative B K) (hone : ∀ i, Y i i.val = 1)
    (hzero : ∀ i j : s, j ≠ i → Y i j.val = 0)
    (D : Derivation ℤ K K) (hd : D ∈ relative B K) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin B s) z) :
    D z = ∑ i : s, D i.val * Y i z := by
  classical
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap B K).injective
  apply chart_expansion (x := (Subtype.val : s → K)) Y hy _ hd
  · rwa [Subtype.range_coe]
  · intro i j
    split
    · subst j
      exact hone i
    · exact hzero i j ‹_›

end Derivation
