/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.ValuationLift
public import AFPublic.Shared.RingTheory.Kaehler.ClosedTensor
import AFPublic.Shared.RingTheory.Derivation.KaehlerIntrinsic
import AFPublic.Shared.RingTheory.Derivation.TensorCriterion
import Mathlib.Tactic

/-! # The subspace of valuatively regular closed one-forms -/

public section

namespace KaehlerDifferential

open Derivation

variable (k L : Type) [Field k] [Field L] [Algebra k L]

/-- The subspace over the constant field used in the comparison of form counts. -/
@[expose] def regularClosed : Submodule k (KaehlerDifferential k L) where
  carrier := {ω | ValuativelyRegular ω ∧ TensorClosed ω}
  zero_mem' := by
    refine ⟨fun _ _ ↦ Submodule.zero_mem _, tensorClosed_of_closed ?_⟩
    intro X _ Y _
    simp
  add_mem' := by
    rintro ω η ⟨hr, hc⟩ ⟨hr', hc'⟩
    refine ⟨fun A ha ↦ Submodule.add_mem _ (hr A ha) (hr' A ha), tensorClosed_of_closed ?_⟩
    intro X hx Y hy
    simp only [map_add, LinearMap.add_apply]
    rw [← closed_of_tensorClosed hc X hx Y hy, ← closed_of_tensorClosed hc' X hx Y hy]
    abel
  smul_mem' := by
    rintro c ω ⟨hr, hc⟩
    refine ⟨?_, tensorClosed_of_closed ?_⟩
    · intro A ha
      obtain ⟨η, he⟩ := hr A ha
      exact ⟨c • η, by rw [LinearMap.map_smul_of_tower, he]⟩
    intro X hx Y hy
    rw [← IsScalarTower.algebraMap_smul L c ω]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Derivation.leibniz,
      (mem_relative _).mp hx, (mem_relative _).mp hy, mul_zero, add_zero]
    rw [← mul_sub, closed_of_tensorClosed hc X hx Y hy]

end KaehlerDifferential
