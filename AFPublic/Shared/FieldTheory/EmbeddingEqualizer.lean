/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Galois.Basic

/-! # The equalizer of two field embeddings -/

namespace AlgHom

open IntermediateField

/-- If an automorphism fixes only base-field elements in the image of an embedding,
it and the pointwise stabilizer of that image generate the full Galois group. -/
public theorem subgroup_eq_top_of_embedding_equalizer {F L N : Type}
    [Field F] [Field L] [Field N] [Algebra F L] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N]
    (x : L →ₐ[F] N) (g : Gal(N/F))
    (he : ∀ a : L, g (x a) = x a → a ∈ Set.range (algebraMap F L))
    (H : Subgroup Gal(N/F)) (hH : ∀ h : Gal(N/F), h.toAlgHom.comp x = x → h ∈ H)
    (hg : g ∈ H) : H = ⊤ := by
  have hfix : x.fieldRange.fixingSubgroup ≤ H := by
    intro h hh
    apply hH h
    apply AlgHom.ext
    intro a
    exact (mem_fixingSubgroup_iff _ _).mp hh (x a) (mem_fieldRange.mpr ⟨a, rfl⟩)
  have hsub := IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr hfix
  have hbot : fixedField H ≤ (⊥ : IntermediateField F N) := by
    intro z hz
    obtain ⟨a, rfl⟩ := mem_fieldRange.mp (hsub hz)
    obtain ⟨b, hb⟩ := he a ((mem_fixedField_iff H _).mp hz g hg)
    exact mem_bot.mpr ⟨b, (x.commutes b).symm.trans (congrArg x hb)⟩
  have ht := IsGalois.fixedField_le_iff_fixingSubgroup_le.mp hbot
  rw [fixingSubgroup_bot] at ht
  exact top_unique ht

end AlgHom
