/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveProduct.FieldMap
import AFPublic.Shared.FieldTheory.IndependentCompositum
import Mathlib.Tactic.Choose

/-! # The constant curve over the product field -/

public section

namespace ParameterCurve

/-- All factors embed in the same field over the product. They agree on the
constant curve, whose image remains linearly disjoint from the product field. -/
theorem curve_product_field {K F E R : Type} [Field K] [IsAlgClosed K] [Field F] [Field E]
    [Field R] [Algebra K F] [Algebra K E] [Algebra K R] [Algebra F E] [IsScalarTower K F E]
    (T : IntermediateField K E) (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    {n : ℕ} [NeZero n] (e : Fin n → F →ₐ[K] R) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra K D) (_ : Algebra R D) (_ : IsScalarTower K R D)
      (η : E →ₐ[K] D) (f : Fin n → E →ₐ[K] D),
      (T.map η).LinearDisjoint R ∧
      (∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a)) ∧
      ∀ r x, x ∈ T → f r x = η x := by
  obtain ⟨D, _, _, _, _, _, _, hg, _⟩ := exists_compositum K R T
  let g := IsScalarTower.toAlgHom K T D
  choose f he hf using fun r ↦ compositum_map T hd ht g hg (e r)
  have heq : T.map (f 0) = g.fieldRange := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (hf 0 ⟨y, hy⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, hf 0 y⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, f 0, f, ?_, he,
    fun r x hx ↦ (hf r ⟨x, hx⟩).trans (hf 0 ⟨x, hx⟩).symm⟩
  rw [heq]
  exact hg

end ParameterCurve
