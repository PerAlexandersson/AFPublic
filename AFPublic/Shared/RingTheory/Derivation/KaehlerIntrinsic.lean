/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerRegular
public import AFPublic.Shared.RingTheory.Kaehler.ClosedTensor
public import AFPublic.Shared.RingTheory.Kaehler.ValuationLift
import Mathlib.Tactic

/-! # Intrinsic regularity and closedness before field extension -/

public section

namespace Derivation

open scoped TensorProduct

variable {k L K : Type} [Field k] [Field L] [Field K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- Contract the alternating tensor of a differential with two derivations. -/
theorem closed_of_tensorClosed {ω : KaehlerDifferential k K}
    (h : KaehlerDifferential.TensorClosed ω) :
    IsClosedFormOn (relative k K) (kaehlerEval k K ω) := by
  obtain ⟨n, u, v, he, ht⟩ := h
  apply isClosedFormOn_kaehlerEval u v he
  intro X hx Y hy
  let f := (kaehlerEval k K).flip
  let B := TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (f X) (f Y))
  have hb (a b : K) :
      B (KaehlerDifferential.D k K a ⊗ₜ[K] KaehlerDifferential.D k K b) = X a * Y b := by
    change kaehlerEval k K (KaehlerDifferential.D k K a) X *
      kaehlerEval k K (KaehlerDifferential.D k K b) Y = _
    rw [kaehlerEval_D hx, kaehlerEval_D hy]
  have hz := congrArg B ht
  simp only [map_sum, map_sub, hb, map_zero] at hz
  simpa only [mul_comm] using hz

/-- Both contraction tests survive pullback from the smaller function field. -/
theorem kaehlerEval_map_regular_closed {ω : KaehlerDifferential k L}
    (hr : KaehlerDifferential.ValuativelyRegular ω)
    (hc : KaehlerDifferential.TensorClosed ω) :
    let α := kaehlerEval k K (KaehlerDifferential.map k k L K ω)
    RegularForm k α ∧ IsClosedFormOn (relative k K) α :=
  ⟨regularForm_kaehlerEval hr.map.dvr, closed_of_tensorClosed hc.map⟩

end Derivation
