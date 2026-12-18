/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ClosedRestriction
public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.FieldTheory.AlgebraicClosure
import AFPublic.Shared.RingTheory.DerivationConstants
import Mathlib.Tactic

/-!
# Coefficients of closed horizontal forms

If a closed form kills directions over a relatively algebraically closed
intermediate field, then evaluating it on a derivation preserving the
intermediate field gives a value there.
-/

public section

namespace Derivation

variable {k L K : Type} [Field k] [Field L] [Field K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- A closed horizontal form takes values in the intermediate field
on all relative derivations preserving that field. -/
theorem IsClosedFormOn.horizontal_value [CharZero L] [Fact (algebraicClosure L K = ⊥)]
    {α : Module.Dual K (Derivation ℤ K K)} (hc : IsClosedFormOn (relative k K) α)
    (hz : ∀ X ∈ relative L K, α X = 0)
    (Y : Derivation ℤ K K) (hY : Y ∈ relative k K)
    (hL : ∀ a : L, Y (algebraMap L K a) ∈ (algebraMap L K).range) :
    α Y ∈ (algebraMap L K).range := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  suffices ha : α Y ∈ algebraicClosure L K by
    rw [Fact.out (p := algebraicClosure L K = ⊥)] at ha
    exact IntermediateField.mem_bot.mp ha
  apply mem_algebraicClosure_iff.mpr
  refine isAlgebraic_of_forall_derivation_eq_zero fun D ↦ ?_
  let X := D.restrictScalars ℤ
  have hx : X ∈ relative L K := (mem_relative _).mpr D.map_algebraMap
  have hx' : X ∈ relative k K := (mem_relative _).mpr fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k L K]
    exact (mem_relative _).mp hx _
  have hb : ⁅X, Y⁆ ∈ relative L K := by
    refine (mem_relative _).mpr fun a ↦ ?_
    obtain ⟨b, he⟩ := hL a
    rw [commutator_apply, ← he, (mem_relative _).mp hx b, (mem_relative _).mp hx a,
      map_zero, sub_zero]
  have h := hc X hx' Y hY
  rw [hz X hx, map_zero, sub_zero, hz _ hb] at h
  exact h

end Derivation
