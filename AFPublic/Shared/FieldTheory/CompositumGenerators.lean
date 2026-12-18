/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Generators of a compositum -/

public section

namespace IntermediateField

/-- Generators of one factor over the base generate the compositum over the other factor. -/
theorem compositum_generators {k C L M I : Type} [Field k] [Field C] [Field L] [Field M]
    [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
    [IsScalarTower k C M] [IsScalarTower k L M]
    (hg : adjoin L (Set.range (algebraMap C M)) = ⊤) (x : I → L)
    (hx : adjoin k (Set.range x) = ⊤) :
    adjoin C (Set.range (algebraMap L M ∘ x)) = ⊤ := by
  let A := adjoin C (Set.range (algebraMap L M ∘ x))
  let B := (A.restrictScalars k).comap (IsScalarTower.toAlgHom k L M)
  have hB : B = ⊤ := by
    apply top_unique
    rw [← hx]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    change (algebraMap L M ∘ x) i ∈ A
    exact subset_adjoin C _ ⟨i, rfl⟩
  have hL : Set.range (algebraMap L M) ⊆ A.toSubfield := by
    rintro _ ⟨a, rfl⟩
    change a ∈ B
    rw [hB]
    exact mem_top
  have hC : Set.range (algebraMap C M) ⊆ A.toSubfield := by
    rintro _ ⟨a, rfl⟩
    exact A.algebraMap_mem a
  have hle := adjoin_le_subfield L (Set.range (algebraMap C M)) hL hC
  rw [hg] at hle
  exact top_unique fun a _ ↦ hle (show a ∈ (⊤ : IntermediateField L M) from mem_top)

end IntermediateField
