/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Closed forms restricted to derivations -/

public section

namespace Derivation

variable {K ι : Type*} [Field K]

local notation "D" => Derivation ℤ K K

/-- A form is closed when its exterior derivative vanishes on all pairs of derivations. -/
@[expose] def IsClosedForm (α : Module.Dual K D) : Prop :=
  ∀ X Y, X (α Y) - Y (α X) = α ⁅X, Y⁆

/-- A form is closed on `U` when its exterior derivative vanishes on pairs from `U`. -/
@[expose] def IsClosedFormOn (U : Submodule K D) (α : Module.Dual K D) : Prop :=
  ∀ X ∈ U, ∀ Y ∈ U, X (α Y) - Y (α X) = α ⁅X, Y⁆

variable [Fintype ι]

/-- A combination of closed forms with coefficients constant along `V` is closed on `V`. -/
theorem isClosedForm_sum_on (V : Submodule K D) (θ : ι → Module.Dual K D)
    (ht : ∀ i, IsClosedFormOn V (θ i)) (c : ι → K) (hc : ∀ X ∈ V, ∀ i, X (c i) = 0) :
    IsClosedFormOn V (∑ i, c i • θ i) := by
  intro X hX Y hY
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, leibniz,
    hc X hX, hc Y hY, mul_zero, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ht i X hX Y hY]

/-- The coefficients of a closed form in an independent family of closed forms are
constant along the derivations annihilated by that family. -/
theorem closed_coefficients (W V : Submodule K D) (hw : W ≤ V)
    (hb : ∀ X ∈ W, ∀ Y ∈ V, ⁅X, Y⁆ ∈ V) (α : Module.Dual K D)
    (θ : ι → Module.Dual K D)
    (ha : ∀ X ∈ W, ∀ Y ∈ V, X (α Y) - Y (α X) = α ⁅X, Y⁆)
    (ht : ∀ i, IsClosedFormOn V (θ i)) (hz : ∀ i, ∀ X ∈ W, θ i X = 0)
    (hi : ∀ c : ι → K, (∀ Y ∈ V, ∑ i, c i * θ i Y = 0) → ∀ i, c i = 0)
    (c : ι → K) (he : ∀ Y ∈ V, α Y = ∑ i, c i * θ i Y) :
    ∀ X ∈ W, ∀ i, X (c i) = 0 := by
  intro X hX
  refine hi (fun i ↦ X (c i)) fun Y hY ↦ ?_
  have hαX : α X = 0 := by
    rw [he X (hw hX)]
    simp only [hz _ X hX, mul_zero, Finset.sum_const_zero]
  have hθ (i : ι) : X (θ i Y) = θ i ⁅X, Y⁆ := by
    have h := ht i X (hw hX) Y hY
    rwa [hz i X hX, map_zero, sub_zero] at h
  have h := ha X hX Y hY
  rw [he Y hY, hαX, map_zero, sub_zero, he _ (hb X hX Y hY), map_sum] at h
  simp only [leibniz, smul_eq_mul, hθ, Finset.sum_add_distrib] at h
  have hzero : (∑ i, θ i Y * X (c i)) = 0 :=
    add_left_cancel (h.trans (add_zero _).symm)
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hzero

end Derivation
