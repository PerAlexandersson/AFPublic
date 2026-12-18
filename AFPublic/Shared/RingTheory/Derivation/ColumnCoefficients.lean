/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Finite coefficient sets for columns in a compositum -/

public section

namespace ParameterCurve

/-- A finite column in a compositum uses only finitely many coefficients from either factor. -/
theorem exists_column_coefficients {B K F I : Type} [Field B] [Field K] [Field F]
    [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Finite I]
    (L : IntermediateField B F) (ht : IntermediateField.adjoin K (L : Set F) = ⊤)
    (w : I → F) : ∃ S : Set K, S.Finite ∧
      ∀ i, w i ∈ IntermediateField.adjoin L (algebraMap K F '' S) := by
  have hL : Set.range (algebraMap L F) = (L : Set F) := by
    ext x
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have htop : IntermediateField.adjoin L (Set.range (algebraMap K F)) = ⊤ := by
    apply IntermediateField.toSubfield_inj.mp
    rw [IntermediateField.adjoin_toSubfield, hL, Set.union_comm]
    simpa only [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] using
      congrArg IntermediateField.toSubfield ht
  have hw (i : I) : w i ∈ IntermediateField.adjoin L (Set.range (algebraMap K F)) := by
    rw [htop]
    exact IntermediateField.mem_top
  choose t hsub hmem using fun i ↦ IntermediateField.exists_finset_of_mem_adjoin (hw i)
  let A : Set F := ⋃ i, (t i : Set F)
  have hA : A.Finite := Set.finite_iUnion fun i ↦ (t i).finite_toSet
  have hAr : A ⊆ Set.range (algebraMap K F) := Set.iUnion_subset hsub
  refine ⟨algebraMap K F ⁻¹' A, hA.preimage (algebraMap K F).injective.injOn, ?_⟩
  intro i
  rw [Set.image_preimage_eq_of_subset hAr]
  exact IntermediateField.adjoin.mono L _ _ (Set.subset_iUnion (fun j ↦ (t j : Set F)) i) (hmem i)

end ParameterCurve
