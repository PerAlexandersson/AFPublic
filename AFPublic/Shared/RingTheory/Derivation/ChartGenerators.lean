/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Generators and denominators for constant curve charts -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]

/-- A finite type constant chart has a finite list of generators over the constants. -/
theorem chart_generators (U : Subalgebra k E) [Algebra.FiniteType k U] :
    ∃ s : Finset E,
      U.toSubring ≤
        Subring.closure ((algebraMap F E '' Set.range (algebraMap k F)) ∪ (s : Set E)) ∧
        (s : Set E) ⊆ U.toSubring := by
  obtain ⟨s, hs⟩ := U.fg_iff_finiteType.mpr (inferInstance : Algebra.FiniteType k U)
  have he : Set.range (algebraMap k E) = algebraMap F E '' Set.range (algebraMap k F) :=
    (congrArg Set.range (funext (IsScalarTower.algebraMap_apply k F E))).trans (Set.range_comp _ _)
  refine ⟨s, ?_, ?_⟩
  · rw [← hs, Algebra.adjoin_eq_ring_closure, he]
  · intro z hz
    change z ∈ U
    rw [← hs]
    exact Algebra.subset_adjoin hz

/-- Each element of the constant fraction field has a nonzero denominator in the chart. -/
theorem chart_fraction_of_isFractionRing (U : Subalgebra k E) (T : IntermediateField k E)
    [Algebra U T] [IsScalarTower U T E] [IsFractionRing U T] (x : E) (hx : x ∈ T) :
    ∃ d ∈ U.toSubring, d ≠ 0 ∧ d * x ∈ U.toSubring := by
  obtain ⟨⟨u, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors U) (⟨x, hx⟩ : T)
  have he := congrArg (algebraMap T E) hd
  simp only [map_mul, ← IsScalarTower.algebraMap_apply U T E] at he
  change x * (d.val : E) = (u : E) at he
  refine ⟨(d.val : E), d.val.property, ?_, ?_⟩
  · exact fun hz ↦ (mem_nonZeroDivisors_iff_ne_zero.mp d.property) (Subtype.ext hz)
  · rw [mul_comm, he]
    exact u.property

end Derivation.LineFrame
