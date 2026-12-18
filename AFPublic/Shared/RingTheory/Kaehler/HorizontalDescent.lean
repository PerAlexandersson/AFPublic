/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerIntrinsic
public import AFPublic.Shared.RingTheory.Derivation.HorizontalConstants
public import AFPublic.Shared.RingTheory.RationalConstants
import AFPublic.Shared.RingTheory.Derivation.RationalVertical
import AFPublic.Shared.RingTheory.Kaehler.BaseIndependent
import AFPublic.Shared.LinearAlgebra.ScalarRange
import Mathlib.Tactic

/-!
# Descending closed forms through rational parameters

For `sec:kernel` we remove the free injection and arrow coordinates.
Regularity kills the rational directions. Closedness forces the
remaining coefficients to belong to the smaller function field.
-/

public section

namespace KaehlerDifferential

open Derivation

variable {k L K : Type} [Field k] [Field L] [Field K] [CharZero L]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
  [Algebra.EssFiniteType L K]

/-- A closed form horizontal over a relatively algebraically closed
field is pulled back from a rational differential on that field. -/
theorem mem_range_of_horizontal [Fact (algebraicClosure L K = ⊥)]
    {ω : KaehlerDifferential k K}
    (hc : IsClosedFormOn (relative k K) (kaehlerEval k K ω))
    (hz : ∀ X ∈ relative L K, kaehlerEval k K ω X = 0) :
    ω ∈ LinearMap.range (map k k L K) := by
  let b := Module.Free.chooseBasis L (KaehlerDifferential k L)
  have he (g : Module.Dual K (KaehlerDifferential k K)) :
      ∃ X ∈ relative k K, (kaehlerEval k K).flip X = g := by
    let d := g.compDer (D k K)
    let X := d.restrictScalars ℤ
    have hx : X ∈ relative k K := (mem_relative _).mpr d.map_algebraMap
    refine ⟨X, hx, ?_⟩
    apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.ext fun a ↦ kaehlerEval_D hx a
  apply LinearMap.mem_range_of_dual_values (map k k L K) b (linearIndependent_map_basis b)
  · intro g hg
    obtain ⟨X, hx, rfl⟩ := he g
    apply hz
    refine (mem_relative _).mpr fun a ↦ ?_
    have h := hg (D k L a)
    rwa [map_D, LinearMap.flip_apply, kaehlerEval_D hx] at h
  · intro g hg
    obtain ⟨X, hx, rfl⟩ := he g
    refine hc.horizontal_value hz X hx fun a ↦ ?_
    have h := hg (D k L a)
    rwa [map_D, LinearMap.flip_apply, kaehlerEval_D hx] at h

/-- Rational directions cannot contribute to an independent family
of valuatively regular closed one-forms. -/
theorem ValuativelyRegular.mem_range_of_rational {I : Type} [Finite I]
    {x : I → K} (hi : AlgebraicIndependent L x)
    (hg : IntermediateField.adjoin L (Set.range x) = ⊤)
    {ω : KaehlerDifferential k K} (h : ValuativelyRegular ω) (hc : TensorClosed ω) :
    ω ∈ LinearMap.range (KaehlerDifferential.map k k L K) := by
  have : Fact (algebraicClosure L K = ⊥) := ⟨hi.algebraicClosure_eq_bot_of_adjoin hg⟩
  exact mem_range_of_horizontal (closed_of_tensorClosed hc)
    ((regularForm_kaehlerEval h.dvr).rational_vertical hi hg)

end KaehlerDifferential
