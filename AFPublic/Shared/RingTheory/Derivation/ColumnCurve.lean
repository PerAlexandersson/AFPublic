/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.CurveModel
public import AFPublic.Shared.RingTheory.Derivation.CurveDifferential
import AFPublic.Shared.RingTheory.Derivation.ChartDenominator
import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import AFPublic.Shared.RingTheory.Derivation.ChartGenerators
import AFPublic.Shared.RingTheory.Derivation.ColumnFrame

/-! # Regular closed forms from a column on a parameter curve -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- On a constant curve a nonzero rational column determines a fractional line.
We choose dual generators on both charts and obtain a regular closed form for
each functional on the overlap vanishing on the two charts. -/
theorem column_curve_differentials
    (T : IntermediateField k E) [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (U V : Subalgebra k E) [IsDedekindDomain U] [IsDedekindDomain V]
    [Algebra.FiniteType k U] [Algebra.FiniteType k V]
    [Algebra U T] [IsScalarTower U T E] [IsFractionRing U T]
    [Algebra V T] [IsScalarTower V T E] [IsFractionRing V T]
    (W : Subring E) (hu : U.toSubring ≤ W) (hv : V.toSubring ≤ W) (hW : ∀ w ∈ W, w ∈ T)
    (huw : ∀ x ∈ W, ∃ d ∈ U.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U.toSubring)
    (hvw : ∀ x ∈ W, ∃ d ∈ V.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ V.toSubring)
    {n : ℕ} (w : Fin n → E) (hw : ∃ i, w i ≠ 0) :
    ∃ (a b : Fin n → E) (D : Derivation ℤ F F → Derivation ℤ E E),
      (∑ i, w i * a i) = 1 ∧ (∑ i, w i * b i) = 1 ∧
      (∀ i j, a i * w j ∈ chart (⊤ : Subalgebra k F) U.toSubring) ∧
      (∀ i j, b i * w j ∈ chart (⊤ : Subalgebra k F) V.toSubring) ∧
      (∀ X ∈ relative k F, ∀ x, D X (algebraMap F E x) = algebraMap F E (X x)) ∧
      (∀ X ∈ relative k F, ∀ x ∈ T, D X x = 0) ∧
      ∀ q : E →ₗ[k] k, (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
        ∃ (p : E →ₗ[F] F) (ω : KaehlerDifferential k F),
          (∀ x ∈ T, p x = algebraMap k F (q x)) ∧
          KaehlerDifferential.ValuativelyRegular ω ∧ KaehlerDifferential.TensorClosed ω ∧
          ∀ X ∈ relative k F, kaehlerEval k F ω X =
            p ((∑ i, b i * D X (w i)) - ∑ i, a i * D X (w i)) := by
  have := chart_dedekind T hd U
  have := chart_dedekind T hd V
  obtain ⟨a, ha, hA⟩ := exists_column_dual _ (chart_denominator T ht U.toSubring _
    le_rfl (chart_fraction_of_isFractionRing U T)) w hw
  obtain ⟨b, hb, hB⟩ := exists_column_dual _ (chart_denominator T ht V.toSubring _
    le_rfl (chart_fraction_of_isFractionRing V T)) w hw
  let A : LineFrame E := ⟨n, w, a, ha⟩
  let B : LineFrame E := ⟨n, w, b, hb⟩
  have haa : A.Compatible A (chart (⊤ : Subalgebra k F) U.toSubring) := ⟨hA, hA⟩
  have hbb : B.Compatible B (chart (⊤ : Subalgebra k F) V.toSubring) := ⟨hB, hB⟩
  have hab : A.Compatible B (chart (⊤ : Subalgebra k F) W) :=
    ⟨fun i j ↦ chart_mono le_rfl hu (hA i j), fun j i ↦ chart_mono le_rfl hv (hB j i)⟩
  obtain ⟨D, hD⟩ := curve_differentials T hd ht _ _ W hu hv hW haa hbb hab
    (extendsAt_of_curve T hd U ht V W hu hv huw hvw haa hbb hab)
  exact ⟨a, b, D, ha, hb, hA, hB, hD⟩

end Derivation.LineFrame
