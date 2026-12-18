/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # Circle dimensions over a larger field -/

public section

namespace Quiver.RepSpace.Spanning

open MvPolynomial Reduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem finrank_span_image_map {σ : Type} (S : Set (MvPolynomial σ k))
    [FiniteDimensional k (Submodule.span k S)] :
    Module.finrank K (Submodule.span K ((map (algebraMap k K)) '' S)) =
      Module.finrank k (Submodule.span k S) := by
  let V := Submodule.span k S
  let b := Module.finBasis k V
  let f := V.subtype ∘ b
  let φ := map (algebraMap k K) (σ := σ)
  have he : Submodule.span k (Set.range f) = V := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hi : LinearIndependent k f :=
    b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hi' : LinearIndependent K (φ ∘ f) := by
    rw [linearIndependent_iff_notMem_span] at hi ⊢
    intro i
    rw [Function.comp_apply, Set.image_comp]
    exact fun h => hi i ((map_mem_span_image_iff _ _).mp h)
  have hspan : Submodule.span K (φ '' S) = Submodule.span K (Set.range (φ ∘ f)) := by
    rw [Set.range_comp]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨p, hp, rfl⟩
      exact (map_mem_span_image_iff _ _).mpr (he.symm ▸ Submodule.subset_span hp)
    · rintro _ ⟨p, hp, rfl⟩
      apply (map_mem_span_image_iff _ _).mpr
      exact he.le (Submodule.subset_span hp)
  rw [hspan, finrank_span_eq_card hi', Fintype.card_fin]

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ} {height : Q → ℕ}

/-- The fixed-dimension circle number of a sincere source is unchanged
by extending an infinite characteristic-zero field. -/
theorem circ_eq_of_field_extension [CharZero k] [CharZero K]
    (hQ : IsAcyclicBy height) (ha : ∀ i, a i ≠ 0) (τ : AIdx a b ≃ VIdx a b) :
    circ K a b = circ k a b := by
  have hs (F : Type) [Field F] [CharZero F] :
      semiInvariants F a (eulerWeightRight b) =
        sourceEvaluationSpan (universalSchofieldPolynomial F τ) :=
    (source_span_of_sincere_acyclic hQ ha (determinantalSpanning_charZero_of_acyclic a hQ)
      τ).trans (schofieldSpan_eq_sourceEvaluationSpan τ)
  have hf := (determinantalSpanning_charZero_of_acyclic (k := k) a hQ).finiteDimensional
    (eulerWeightRight b)
  rw [hs k, sourceEvaluationSpan_eq_coefficientSpan, sourceCoefficientSpan] at hf
  unfold circ
  rw [hs K, hs k, ← map_universalSchofieldPolynomial (k := k),
    sourceEvaluationSpan_eq_coefficientSpan, sourceEvaluationSpan_eq_coefficientSpan,
    sourceCoefficientSpan_map]
  exact finrank_span_image_map _

/-- Target sections over the extension field have the original circle dimension. -/
theorem finrank_target_eq_circ_of_field_extension [CharZero k] [CharZero K]
    (hQ : IsAcyclicBy height) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (τ : AIdx a b ≃ VIdx a b) :
    Module.finrank K (semiInvariants K b (coordLeftEulerWeight a)) = circ k a b := by
  rw [← circ_eq_of_field_extension (K := K) hQ ha τ]
  symm
  apply circ_eq_finrank_target_of_spans τ
  · exact source_span_of_sincere_acyclic hQ ha (determinantalSpanning_charZero_of_acyclic a hQ) τ
  · apply target_span_of_source_span_opposite
    apply source_span_of_sincere_acyclic (isAcyclicBy_opposite hQ) (fun i => hb i.unop)
    exact determinantalSpanning_charZero_of_acyclic _ (isAcyclicBy_opposite hQ)

end Quiver.RepSpace.Spanning
