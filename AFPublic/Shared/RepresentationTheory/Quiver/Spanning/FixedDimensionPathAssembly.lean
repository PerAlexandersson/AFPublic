/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.OriginalPathSpanning
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereWeightUniqueness
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Fixed-dimension assembly after exact path-to-Schofield conversion

## Main declarations

* `determinantalSpanning_of_pathDeterminant_conversion`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction MvPolynomial

variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The fixed-dimension A7 assembly. Once every nonzero path determinant is an actual
Schofield determinant up to a constant unit, sincerity and Euler-weight injectivity force
ONE target dimension for the entire weight space. This theorem assumes only that concrete
polynomial conversion, and uses the already proved full A6 path spanning equality. -/
theorem determinantalSpanning_of_pathDeterminant_conversion {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i)
    (hconvert : ∀ P ∈ finitePathMatrixDeterminants (k := k) a, P ≠ 0 →
      ∃ (b : Q → ℕ) (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) (u : kˣ),
        P = (u : k) • schofieldPolyLeft τ B) : DeterminantalSpanning k a := by
  classical
  intro θ hθ
  have hs := semiInvariants_eq_span_selected_finitePathDeterminants (k := k) a height
    (fun i j e ↦ hQ i j ⟨e⟩) ha θ
  have hex : ∃ P, P ∈ finitePathMatrixDeterminants (k := k) a ∩
      (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k)) ∧ P ≠ 0 := by
    by_contra h
    push Not at h
    apply hθ
    rw [hs, Submodule.span_eq_bot]
    exact h
  obtain ⟨P, hP, hP0⟩ := hex
  obtain ⟨b, τ, B, u, hu⟩ := hconvert P hP.1 hP0
  have hPb : P ∈ semiInvariants k a (eulerWeightRight b) := by
    rw [hu]
    exact Submodule.smul_mem _ _ (schofieldPolyLeft_mem_semiInvariants τ B)
  have hweight := semiInvariant_weight_unique_of_sincere ha hP0 hP.2 hPb
  refine ⟨b, τ, fun i _ ↦ congrFun hweight i, ?_⟩
  apply le_antisymm
  · rw [hs]
    apply Submodule.span_le.mpr
    intro R hR
    by_cases hR0 : R = 0
    · rw [hR0]
      exact Submodule.zero_mem _
    obtain ⟨b', τ', B', u', hu'⟩ := hconvert R hR.1 hR0
    have hRb : R ∈ semiInvariants k a (eulerWeightRight b') := by
      rw [hu']
      exact Submodule.smul_mem _ _ (schofieldPolyLeft_mem_semiInvariants τ' B')
    have hb : b' = b := eulerWeightRight_injective_of_acyclic hQ
      ((semiInvariant_weight_unique_of_sincere ha hR0 hR.2 hRb).symm.trans hweight)
    subst b'
    rw [hu']
    apply Submodule.smul_mem
    rw [← schofieldPolyLeft_span_eq τ' τ]
    exact Submodule.subset_span ⟨B', rfl⟩
  · apply Submodule.span_le.mpr
    rintro R ⟨B', rfl⟩
    rw [hweight]
    exact schofieldPolyLeft_mem_semiInvariants τ B'

end Quiver.RepSpace.Spanning
