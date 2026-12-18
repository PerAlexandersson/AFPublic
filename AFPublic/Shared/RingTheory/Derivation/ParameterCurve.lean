/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ColumnCurve
public import AFPublic.Shared.RingTheory.CurveNormalization
import AFPublic.Shared.RingTheory.Derivation.EmbeddedChart
import AFPublic.Shared.RingTheory.InverseParameter
import AFPublic.Shared.RingTheory.CurveSections.NormalizedCharts

/-! # Constructing the affine cover of a parameter curve -/

public section

namespace ParameterCurve

open Derivation Derivation.LineFrame

variable {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- The two normalized affine charts of a parameter curve give regular closed
forms on the coefficient field for every nonzero rational column. -/
theorem parameter_differentials
    (T : IntermediateField k E) [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (t : T) (ht' : Transcendental k t)
    {n : ℕ} (w : Fin n → E) (hw : ∃ i, w i ≠ 0) :
    let U := ((integralClosure (Algebra.adjoin k {t}) T).restrictScalars k).map T.val
    let V := ((integralClosure (Algebra.adjoin k {t⁻¹}) T).restrictScalars k).map T.val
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
  let U := (integralClosure (Algebra.adjoin k {t}) T).restrictScalars k
  let V := (integralClosure (Algebra.adjoin k {t⁻¹}) T).restrictScalars k
  obtain ⟨W, hW, hu, hv, _⟩ := normalized_charts T hd t ht'
  have hf := (exists_parameter (k := k) (T := T)).1
  have hi : Transcendental k t⁻¹ := fun h ↦ ht' (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hu₁, hu₂, hu₃⟩ := normalization hf t ht'
  obtain ⟨hv₁, hv₂, hv₃⟩ := normalization hf t⁻¹ hi
  obtain ⟨dU, fU, aU, sU, rU⟩ := embedded_chart T U
  obtain ⟨dV, fV, aV, sV, rV⟩ := embedded_chart T V
  exact column_curve_differentials T hd ht (U.map T.val) (V.map T.val)
    W.toSubring hu.first hu.second (fun _ hx ↦ hW hx) hv.denominator hu.denominator w hw

end ParameterCurve
