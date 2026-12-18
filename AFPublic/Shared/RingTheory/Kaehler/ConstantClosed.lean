/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Separable
public import AFPublic.Shared.RingTheory.Kaehler.ClosedTensor
public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Derivation.Lie
import AFPublic.Shared.RingTheory.Derivation.KaehlerIntrinsic
import AFPublic.Shared.RingTheory.Derivation.TensorCriterion
import TauCeti.RingTheory.Derivation.FormallyEtale

/-! # Closedness descends under separable changes of constants -/

public section

namespace KaehlerDifferential

open Derivation

variable {k C L M : Type} [Field k] [Field C] [Field L] [Field M]
  [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
  [IsScalarTower k C M] [IsScalarTower k L M]

/-- Pullback commutes with contraction against a lift of a derivation. -/
theorem eval_constant_extension (ω : KaehlerDifferential k L)
    {X : Derivation ℤ L L} {U : Derivation ℤ M M}
    (hx : X ∈ relative k L) (hu : U ∈ relative C M)
    (he : ∀ a, U (algebraMap L M a) = algebraMap L M (X a)) :
    kaehlerEval C M (map k C L M ω) U = algebraMap L M (kaehlerEval k L ω X) := by
  have hmap : (((kaehlerEval C M).flip U).restrictScalars L).comp (map k C L M) =
      (Algebra.linearMap L M).comp ((kaehlerEval k L).flip X) := by
    apply Derivation.liftKaehlerDifferential_unique
    refine Derivation.ext fun a ↦ ?_
    change kaehlerEval C M (map k C L M (D k L a)) U =
      algebraMap L M (kaehlerEval k L (D k L a) X)
    rw [map_D, kaehlerEval_D hu, kaehlerEval_D hx, he]
  exact LinearMap.congr_fun hmap ω

/-- Closedness descends whenever each relative derivation lifts.
The commutator of two lifts automatically lifts their commutator. -/
theorem TensorClosed.of_lifts {ω : KaehlerDifferential k L}
    (hω : TensorClosed (KaehlerDifferential.map k C L M ω))
    (lift : ∀ X ∈ relative k L, ∃ U ∈ relative C M,
      ∀ a, U (algebraMap L M a) = algebraMap L M (X a)) : TensorClosed ω := by
  refine tensorClosed_of_closed fun X hx Y hy ↦ ?_
  obtain ⟨U, hU, hu⟩ := lift X hx
  obtain ⟨V, hV, hv⟩ := lift Y hy
  have hb (a : L) : ⁅U, V⁆ (algebraMap L M a) = algebraMap L M (⁅X, Y⁆ a) := by
    rw [commutator_apply, commutator_apply, hv, hu, hu, hv, map_sub]
  have hxy : ⁅X, Y⁆ ∈ relative k L := vertical_bracket (⊥ : IntermediateField k L) X hx Y hy
  have huv : ⁅U, V⁆ ∈ relative C M := vertical_bracket (⊥ : IntermediateField C M) U hU V hV
  have hc := closed_of_tensorClosed hω U hU V hV
  rw [eval_constant_extension ω hy hV hv, eval_constant_extension ω hx hU hu,
    eval_constant_extension ω hxy huv hb, hu, hv, ← map_sub] at hc
  exact (algebraMap L M).injective hc

variable [Algebra.IsSeparable k C] [Algebra.IsSeparable L M]

/-- Extend across the separable extension. The lift kills the algebraic constants. -/
theorem exists_constant_lift (X : Derivation ℤ L L) (hx : X ∈ relative k L) :
    ∃ U ∈ relative C M, ∀ a, U (algebraMap L M a) = algebraMap L M (X a) := by
  let : Algebra.FormallyEtale L M := Algebra.FormallyEtale.of_isSeparable L M
  let : Algebra.FormallyEtale k C := Algebra.FormallyEtale.of_isSeparable k C
  let d := ((Algebra.linearMap L M).comp ((kaehlerEval k L).flip X)).compDer (D k L)
  let U := d.extendOfFormallyEtale M
  refine ⟨U.restrictScalars ℤ, (mem_relative _).mpr fun c ↦ ?_, fun a ↦ ?_⟩
  · change (U.compAlgebraMap C) c = 0
    rw [← liftKaehlerDifferential_comp_D, Subsingleton.elim (D k C c) 0, map_zero]
  · change d.extendOfFormallyEtale M (algebraMap L M a) = _
    rw [extendOfFormallyEtale_algebraMap]
    exact congrArg (algebraMap L M) (kaehlerEval_D hx a)

/-- A Kähler differential is closed if its image after separable algebraic extensions
of the constants and the ambient field is closed. -/
theorem TensorClosed.of_constant_extension {ω : KaehlerDifferential k L}
    (hω : TensorClosed (KaehlerDifferential.map k C L M ω)) : TensorClosed ω := by
  exact hω.of_lifts exists_constant_lift

end KaehlerDifferential
