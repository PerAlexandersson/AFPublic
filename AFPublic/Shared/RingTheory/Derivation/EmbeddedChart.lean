/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.DedekindDomain.Basic
import AFPublic.Shared.RingTheory.DedekindTransport

/-! # Viewing an affine curve chart in the ambient field -/

public section

namespace ParameterCurve

variable {k E : Type} [Field k] [Field E] [Algebra k E] (T : IntermediateField k E)

/-- Transport a chart into the compositum, retaining the curve as its fraction field. -/
theorem embedded_chart (U : Subalgebra k T) [IsDedekindDomain U]
    [Algebra.FiniteType k U] [IsFractionRing U T] :
    let S := U.map T.val
    IsDedekindDomain S ∧ Algebra.FiniteType k S ∧
      ∃ _ : Algebra S T, IsScalarTower S T E ∧ IsFractionRing S T := by
  let S := U.map T.val
  let e : U ≃ₐ[k] S := U.equivMapOfInjective T.val T.val.injective
  let : Algebra S T := ((algebraMap U T).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  refine ⟨e.toRingEquiv.dedekindDomain, Algebra.FiniteType.equiv inferInstance e,
    inferInstance, ?_, IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv (fun _ ↦ rfl)⟩
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply x).symm

/-- A common localization stays a common localization after applying the embedding. -/
theorem embedded_overlap (U W : Subalgebra k T) (hu : U ≤ W)
    (hw : ∀ x ∈ W, ∃ d ∈ U, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ U) :
    (U.map T.val).toSubring ≤ (W.map T.val).toSubring ∧
      ∀ x ∈ (W.map T.val).toSubring, ∃ d ∈ (U.map T.val).toSubring,
        d ≠ 0 ∧ d⁻¹ ∈ (W.map T.val).toSubring ∧ d * x ∈ (U.map T.val).toSubring := by
  refine ⟨fun _ h ↦ Subalgebra.map_mono hu h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, hn, hi, hdx⟩ := hw x hx
  exact ⟨T.val d, ⟨d, hd, rfl⟩, (map_ne_zero T.val).mpr hn, ⟨d⁻¹, hi, map_inv₀ T.val d⟩,
    ⟨d * x, hdx, map_mul T.val d x⟩⟩

end ParameterCurve
