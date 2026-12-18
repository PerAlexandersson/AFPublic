/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MarkedDirection
import AFPublic.Shared.RingTheory.Derivation.ColumnDirections

/-! # Simultaneous realization of all coefficient velocities on marked curves -/

public section

namespace ParameterCurve

/-- One finite family of marked curves supplies the forms and expands every
velocity on the given column. The family may be empty for a constant column. -/
theorem marked_directions {B K F I : Type} [Field B] [CharZero B] [Field K] [IsAlgClosed K]
    [Field F] [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Fintype I]
    (L : IntermediateField B F) (hl : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) (w : I → F) (hne : w ≠ 0) :
    ∃ (s : Set K) (_ : Fintype s) (Z : s → Derivation ℤ F F),
      AlgebraicIndependent B (Subtype.val : s → K) ∧
      (∀ i, HasMarkedDirection L i.val w (Z i)) ∧
      (∀ i, ∀ x ∈ L, Z i x = 0) ∧
      (∀ i, ∃ d : Derivation ℤ K K, ∀ a,
        Z i (algebraMap K F a) = algebraMap K F (d a)) ∧
      ∀ (D : Derivation ℤ F F) (d : Derivation ℤ K K), (∀ x ∈ L, D x = 0) →
        (∀ a, D (algebraMap K F a) = algebraMap K F (d a)) →
        ∀ j, D (w j) = ∑ i : s, algebraMap K F (d i.val) * Z i (w j) := by
  obtain ⟨S, s, hs, Y, Z, _, _, hi, hw, hy, hz, hc, hD⟩ := column_directions L hl ht w
  exact ⟨s, hs, Z, hi, fun i ↦ marked_direction L (hy i) (Z i) (hz i) (hc i) w hne hw,
    hz, fun i ↦ ⟨Y i, hc i⟩, hD⟩

end ParameterCurve
