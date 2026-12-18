/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RingTheory.Derivation.PrescribedValues

/-! # Splitting derivations along independent coordinate families -/

public section

namespace Derivation

/-- Relative derivations split into directions annihilating the two disjoint families
of a jointly algebraically independent tuple. -/
theorem split_directions {F K ι τ : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [Finite τ] {z : ι → K} {w : τ → K} (hzw : AlgebraicIndependent F (Sum.elim z w))
    {X : Derivation ℤ K K} (hX : X ∈ relative F K) :
    ∃ P ∈ relative F K, ∃ Q ∈ relative F K,
      X = P + Q ∧ (∀ i, P (z i) = 0) ∧ (∀ j, Q (w j) = 0) := by
  obtain ⟨D, hD⟩ := hzw.exists_derivation (Sum.elim (fun _ ↦ 0) (fun j ↦ X (w j)))
  let P := D.restrictScalars ℤ
  have hP : P ∈ relative F K := (mem_relative _).mpr D.map_algebraMap
  refine ⟨P, hP, X - P, (relative F K).sub_mem hX hP, ?_, fun i ↦ hD (.inl i), fun j ↦ ?_⟩
  · rw [add_comm, sub_add_cancel]
  · change X (w j) - P (w j) = 0
    exact sub_eq_zero.mpr (hD (.inr j)).symm

end Derivation
