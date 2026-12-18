/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # A ground field for a one-variable presentation -/

public section

namespace Derivation

/-- In a finitely generated field extension, any transcendental element can serve
as the variable of a rational function field over an enlarged ground field. -/
theorem exists_curve_ground {k K : Type} [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] {t : K} (ht : Transcendental k t) :
    ∃ E : IntermediateField k K,
      Transcendental E t ∧ FiniteDimensional (IntermediateField.adjoin E ({t} : Set K)) K := by
  let x : Unit → K := fun _ ↦ t
  have hx : AlgebraicIndependent k x := (algebraicIndependent_singleton_iff ()).mpr ht
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset hx.coe_range
  let i : S := ⟨t, hS ⟨(), rfl⟩⟩
  let s := (Subtype.val : S → K) '' ({i} : Set S)ᶜ
  let E := IntermediateField.adjoin k s
  have htE : Transcendental E t :=
    (IntermediateField.transcendental_adjoin_iff (s := s)).mpr
      (hB.1.transcendental_adjoin (i := i) (s := ({i} : Set S)ᶜ) (by simp))
  have heq : s ∪ {t} = Set.range (Subtype.val : S → K) := by
    change (Subtype.val : S → K) '' ({i} : Set S)ᶜ ∪ {t} = _
    have hi : (Subtype.val : S → K) '' ({i} : Set S) = {t} := Set.image_singleton
    rw [← hi, ← Set.image_union, Set.compl_union_self, Set.image_univ]
  let F := IntermediateField.adjoin E ({t} : Set K)
  have hF : F.restrictScalars k =
      IntermediateField.adjoin k (Set.range (Subtype.val : S → K)) := by
    change (IntermediateField.adjoin (IntermediateField.adjoin k s) {t}).restrictScalars k = _
    rw [IntermediateField.adjoin_adjoin_left, heq]
  have hAlg : Algebra.IsAlgebraic (F.restrictScalars k) K := by
    rw [hF]
    exact hB.isAlgebraic_field
  let _ : Algebra.IsAlgebraic F K := hAlg
  let _ : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k (F.restrictScalars k) K
  exact ⟨E, htE, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

end Derivation
