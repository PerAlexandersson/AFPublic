/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExtension
public import AFPublic.Shared.RingTheory.CurveBaseChange
public import Mathlib.FieldTheory.LinearDisjoint
import AFPublic.Shared.RingTheory.DedekindTransport
import AFPublic.Shared.RingTheory.Derivation.ChartDenominator
import AFPublic.Shared.RingTheory.Derivation.ChartGenerators
import AFPublic.Shared.RingTheory.Derivation.ChartTensor
import AFPublic.Shared.RingTheory.Derivation.CurveFiber

/-! # Extending line presentations on a constant Dedekind curve -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
  (T : IntermediateField k E) [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
  [Module.Finite (RatFunc k) T] (hd : T.LinearDisjoint F)
  (U : Subalgebra k E) [IsDedekindDomain U] [Algebra.FiniteType k U]
  [Algebra U T] [IsScalarTower U T E] [IsFractionRing U T]

open scoped TensorProduct

omit [CharZero k] [IsAlgClosed k] in
private theorem chart_inclusion (T : IntermediateField k E) (U : Subalgebra k E)
    [Algebra U T] [IsScalarTower U T E] : U ≤ T.toSubalgebra := by
  intro x hx
  have he := IsScalarTower.algebraMap_apply U T E (⟨x, hx⟩ : U)
  change x = (algebraMap U T (⟨x, hx⟩ : U) : E) at he
  exact he ▸ (algebraMap U T _).property

private theorem curve_base (T : IntermediateField k E) [Algebra (RatFunc k) T]
    [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T] (U : Subalgebra k E)
    [IsDedekindDomain U] [Algebra.FiniteType k U] [Algebra U T] [IsScalarTower U T E]
    [IsFractionRing U T] (K : Type) [Field K] [Algebra k K] :
    IsDedekindDomain (U ⊗[k] K) := by
  have : IsScalarTower k U T := IsScalarTower.of_algebraMap_eq fun a ↦ by
    apply (algebraMap T E).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  exact Algebra.TensorProduct.isDedekindDomain_of_curve k U T K

include hd

/-- Extending the scalars of either constant chart to the coefficient field
gives a Dedekind subring of the ambient field. -/
theorem chart_dedekind : IsDedekindDomain (chart (⊤ : Subalgebra k F) U.toSubring) := by
  have := curve_base T U F
  let L : Subalgebra k F := ⊤
  let : Algebra L (chart L U.toSubring) := chartAlgebra L U.toSubring
  obtain ⟨e⟩ := chart_tensor L U T hd (chart_inclusion T U)
  let e₁ := (Algebra.TensorProduct.comm k U F).toRingEquiv
  let e₂ := (Algebra.TensorProduct.congr (Subalgebra.topEquiv (R := k) (A := F)).symm
    (AlgEquiv.refl : U ≃ₐ[k] U)).toRingEquiv
  exact ((e₁.trans e₂).trans e.toRingEquiv).dedekindDomain

/-- A constant affine curve chart has comparable principal ideals on the local rings
of every fiber over every coefficient subalgebra. -/
theorem chartModel_of_curve (W : Subring E) (hu : U.toSubring ≤ W)
    (hw : ∀ x ∈ W, ∃ d ∈ U.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U.toSubring)
    (L : Subalgebra k F) : ChartModel L U.toSubring W := by
  refine ⟨chart_generators U, hu, hw, ?_⟩
  let : Algebra L (chart L U.toSubring) := chartAlgebra L U.toSubring
  obtain ⟨e⟩ := chart_tensor L U T hd (chart_inclusion T U)
  exact comparableFibers_of_tensor e (curve_base T U)

/-- Every fractional line presentation on the two charts of a constant Dedekind
curve extends to every valuation of the coefficient field over the constants. -/
theorem extendsAt_of_curve (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (V : Subalgebra k E) [IsDedekindDomain V] [Algebra.FiniteType k V]
    [Algebra V T] [IsScalarTower V T E] [IsFractionRing V T]
    (W : Subring E) (hu : U.toSubring ≤ W) (hv : V.toSubring ≤ W)
    (huw : ∀ x ∈ W, ∃ d ∈ U.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U.toSubring)
    (hvw : ∀ x ∈ W, ∃ d ∈ V.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ V.toSubring)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U.toSubring))
    (hb : B.Compatible B (chart (⊤ : Subalgebra k F) V.toSubring))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W))
    (L : Subalgebra k F) (hL : ∀ a : F, a ∈ L ∨ a⁻¹ ∈ L) :
    ExtendsAt U.toSubring V.toSubring W A B L :=
  extendsAt_of_chartModels hL (chartModel_of_curve T hd U W hu huw L)
    (chartModel_of_curve T hd V W hv hvw L)
    (chart_denominator T ht U.toSubring W hu (chart_fraction_of_isFractionRing U T)) ha hb hab

end Derivation.LineFrame
