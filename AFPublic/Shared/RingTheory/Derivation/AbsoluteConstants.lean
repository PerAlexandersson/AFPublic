/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.RingTheory.Derivation.Algebraic

/-! # Common constants of absolute derivations -/

public section

namespace Derivation

/-- In an algebraically closed field of characteristic zero, the elements killed
by a family of absolute derivations form an algebraically closed intermediate field. -/
theorem exists_absolute_constants {C I : Type} [Field C] [CharZero C] [IsAlgClosed C]
    (d : I → Derivation ℤ C C) :
    ∃ B : IntermediateField ℚ C, IsAlgClosed B ∧ ∀ x : C, x ∈ B ↔ ∀ i, d i x = 0 := by
  let B : IntermediateField ℚ C :=
    { carrier := {x | ∀ i, d i x = 0}
      algebraMap_mem' q i := by
        change d i (q : C) = 0
        rw [Rat.cast_def, (d i).leibniz_div]
        simp only [(d i).map_intCast, (d i).map_natCast, smul_zero, sub_zero]
      add_mem' hx hy i := by simp only [map_add, hx i, hy i, add_zero]
      mul_mem' hx hy i := by simp only [(d i).leibniz, hx i, hy i, smul_zero, add_zero]
      inv_mem' x hx i := by simp only [(d i).leibniz_inv, hx i, smul_zero] }
  refine ⟨B, (IsAlgClosed.algebraicClosure_eq_bot_iff B C).mp ?_, fun _ ↦ Iff.rfl⟩
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxa : IsAlgebraic B x := mem_algebraicClosure_iff.mp hx
  have hxB : x ∈ B := by
    change ∀ i, d i x = 0
    intro i
    exact (d i).apply_eq_zero_of_isAlgebraic (B := B.toSubalgebra.restrictScalars ℤ)
      (fun z hz ↦ (show ∀ j, d j z = 0 from hz) i) hxa
  exact IntermediateField.mem_bot.mpr ⟨⟨x, hxB⟩, rfl⟩

end Derivation
