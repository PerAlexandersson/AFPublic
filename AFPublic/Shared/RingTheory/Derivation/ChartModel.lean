/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection
public import Mathlib.RingTheory.FiniteType

/-! # The coefficient algebra of a curve chart -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- View the chart as an algebra over its ring of coefficients. -/
@[expose, instance_reducible] noncomputable def chartAlgebra (L : Subalgebra k F) (U : Subring E) :
    Algebra L (chart L U) :=
  (((algebraMap F E).comp L.val.toRingHom).codRestrict (chart L U) (fun a ↦
    Subring.subset_closure (Or.inl ⟨a.val, a.property, rfl⟩))).toAlgebra

/-- A finite generating set of the constant chart also generates the chart
over its coefficient algebra. -/
theorem chart_finiteType (L : Subalgebra k F) (U : Subring E)
    (h : ∃ s : Finset E,
      U ≤ Subring.closure ((algebraMap F E '' Set.range (algebraMap k F)) ∪ (s : Set E)) ∧
        (s : Set E) ⊆ U) :
    letI := chartAlgebra L U; Algebra.FiniteType L (chart L U) := by
  let : Algebra L (chart L U) := chartAlgebra L U
  let : Algebra L E := ((algebraMap F E).comp L.val.toRingHom).toAlgebra
  obtain ⟨s, hU, hs⟩ := h
  let B := Algebra.adjoin L (s : Set E)
  have hUB : U ≤ B.toSubring := by
    refine hU.trans (Subring.closure_le.mpr ?_)
    rintro _ (⟨_, ⟨a, rfl⟩, rfl⟩ | h)
    · exact B.algebraMap_mem ⟨algebraMap k F a, L.algebraMap_mem a⟩
    · exact Algebra.subset_adjoin h
  have hCB : chart L U ≤ B.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · exact B.algebraMap_mem ⟨a, ha⟩
    · exact hUB h
  let C : Subalgebra L E :=
    { chart L U with
      algebraMap_mem' := fun a ↦ Subring.subset_closure (Or.inl ⟨a.val, a.property, rfl⟩) }
  have hBC : B ≤ C := Algebra.adjoin_le fun _ h ↦ Subring.subset_closure (Or.inr (hs h))
  let f : B →ₐ[L] chart L U :=
    { toRingHom := B.val.toRingHom.codRestrict _ (fun b ↦ hBC b.property)
      commutes' := fun _ ↦ Subtype.ext rfl }
  have hf : Function.Surjective f := fun b ↦ ⟨⟨b.val, hCB b.property⟩, Subtype.ext rfl⟩
  let : Algebra.FiniteType L B := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  exact Algebra.FiniteType.of_surjective f hf

/-- Nonzero coefficients stay nonzero in the chart and become invertible
after passing to the full coefficient field. -/
theorem chart_units (L : Subalgebra k F) (U : Subring E) :
    letI := chartAlgebra L U; ∀ a : L, a ≠ 0 →
      (algebraMap L (chart L U) a : E) ≠ 0 ∧
        (algebraMap L (chart L U) a : E)⁻¹ ∈ chart (⊤ : Subalgebra k F) U := by
  intro a ha
  have ha' : a.val ≠ 0 := fun hz ↦ ha (Subtype.ext hz)
  change algebraMap F E a.val ≠ 0 ∧
    (algebraMap F E a.val)⁻¹ ∈ chart (⊤ : Subalgebra k F) U
  refine ⟨?_, ?_⟩
  · simpa only [map_zero] using (algebraMap F E).injective.ne ha'
  · rw [← map_inv₀]
    exact Subring.subset_closure (Or.inl ⟨a.val⁻¹, trivial, rfl⟩)

end Derivation.LineFrame
