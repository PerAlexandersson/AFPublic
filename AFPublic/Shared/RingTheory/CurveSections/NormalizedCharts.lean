/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import AFPublic.Shared.RingTheory.Derivation.CurveModel
public import AFPublic.Shared.RingTheory.InverseParameter
import AFPublic.Shared.RingTheory.Derivation.EmbeddedChart
import AFPublic.Shared.RingTheory.CurveNormalization

/-! # A common normalized cover for branch extension and specialization -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
/-- The same powers used for patching give the denominators on the overlap. -/
theorem ReciprocalBounds.denominator {U V W : Subalgebra K E} {t : E}
    (h : ReciprocalBounds U V W t) (x : E) (hx : x ∈ W.toSubring) :
    ∃ d ∈ V.toSubring, d ≠ 0 ∧ d⁻¹ ∈ W.toSubring ∧ d * x ∈ V.toSubring := by
  obtain ⟨m, hm⟩ := h.clear x hx
  refine ⟨t⁻¹ ^ m, V.pow_mem h.reciprocal m, pow_ne_zero m (inv_ne_zero h.ne), ?_, hm⟩
  rw [← inv_pow, inv_inv]
  exact W.pow_mem (h.first h.param) m

/-- One overlap suffices for prescribing a generator at any valuation
and for specializing high twists over any coefficient algebra. -/
theorem normalized_charts (T : IntermediateField K E) [Algebra (RatFunc K) T]
    [IsScalarTower K (RatFunc K) T] [Module.Finite (RatFunc K) T] (hd : T.LinearDisjoint F)
    (t : T) (ht : Transcendental K t) :
    let U := ((integralClosure (Algebra.adjoin K {t}) T).restrictScalars K).map T.val
    let V := ((integralClosure (Algebra.adjoin K {t⁻¹}) T).restrictScalars K).map T.val
    ∃ W : Subalgebra K E, W ≤ T.toSubalgebra ∧
      ReciprocalBounds U V W (t : E) ∧ ReciprocalBounds V U W (t : E)⁻¹ ∧
      ∀ L : Subalgebra K F, ChartModel L U.toSubring W.toSubring ∧
        ChartModel L V.toSubring W.toSubring := by
  let U := (integralClosure (Algebra.adjoin K {t}) T).restrictScalars K
  let V := (integralClosure (Algebra.adjoin K {t⁻¹}) T).restrictScalars K
  let W := (integralClosure (Algebra.adjoin K {t, t⁻¹}) T).restrictScalars K
  have hf := (exists_parameter (k := K) (T := T)).1
  have hi : Transcendental K t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨_, _, _⟩ := normalization hf t ht
  obtain ⟨_, _, _⟩ := normalization hf t⁻¹ hi
  obtain ⟨_, _, _, _, _⟩ := embedded_chart T U
  obtain ⟨_, _, _, _, _⟩ := embedded_chart T V
  have h := (laurent_bounds hf t ht).map T.val
  have h' := (laurent_bounds hf t⁻¹ hi).map T.val
  rw [inv_inv, Set.pair_comm, map_inv₀] at h'
  have hw : W.map T.val ≤ T.toSubalgebra := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact ⟨W.map T.val, hw, h, h', fun L ↦
    ⟨chartModel_of_curve T hd (U.map T.val) _ h.first h'.denominator L,
      chartModel_of_curve T hd (V.map T.val) _ h.second h.denominator L⟩⟩

end ParameterCurve
