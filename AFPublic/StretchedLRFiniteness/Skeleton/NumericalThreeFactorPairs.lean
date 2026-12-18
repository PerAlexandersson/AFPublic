/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
public import AFPublic.Shared.RingTheory.MvPolynomial.MixedPrimeCoprimeSections
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Independent sections in every actual mixed-factor weight space -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ} {τ : AIdx a b ≃ VIdx a b}

/-- Factor weight spaces have two independent members for structural reasons;
this is not assumed as a separate factor-dimension input. -/
theorem CharacterPrimeFactorization.exists_source_independent_pair
    (F : CharacterPrimeFactorization τ) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : Sincere a) (i : Fin F.count) :
    ∃ f g : MvPolynomial (RepVar a) ℂ,
      f ∈ semiInvariants ℂ a (F.sourceWeight i) ∧
      g ∈ semiInvariants ℂ a (F.sourceWeight i) ∧ LinearIndependent ℂ ![f, g] := by
  let _ : Infinite (TargetFunctionField b) :=
    Infinite.of_injective (algebraMap ℂ (TargetFunctionField b)) (algebraMap ℂ _).injective
  have hθ : F.sourceWeight i ≠ 0 := by
    intro hz
    have hh := F.source_character i
    rw [hz] at hh
    apply not_irreducible_of_mem_zero_weight hQ hh
    simpa only [genericRight_eq_atGenericTarget] using F.generic_irreducible i
  have hle : sourceEvaluationSpan (F.factor i) ≤ semiInvariants ℂ a (F.sourceWeight i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact specializeRight_mem_semiInvariants_of_generic (F.source_character i) y
  have hex : ∃ y : RepVar b → ℂ, specializeRight y (F.factor i) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply (F.irreducible i).ne_zero
    apply MvPolynomial.funext
    intro x
    have he := congrArg (eval (x ∘ Sum.inl)) (hn (x ∘ Sum.inr))
    rw [eval_specializeRight, map_zero] at he
    have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    rw [hx] at he
    exact he
  obtain ⟨y, hy⟩ := hex
  let f := specializeRight y (F.factor i)
  have hf : f ∈ sourceEvaluationSpan (F.factor i) :=
    Submodule.subset_span (Set.mem_range_self y)
  have hunit : ¬IsUnit f := by
    intro hu
    obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    apply hθ
    exact eq_zero_of_C_mem_semiInvariants hc.ne_zero (he ▸ hle hf) ha
  have hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ g ∈ sourceEvaluationSpan (F.factor i), ¬p ∣ g := by
    intro p hp
    obtain ⟨z, hz⟩ := source_evaluation_gcdOne_of_mixed_prime (F.factor i)
      (F.irreducible i) (F.flip_generic_irreducible i) p hp
    exact ⟨specializeRight z (F.factor i), Submodule.subset_span (Set.mem_range_self z), hz⟩
  obtain ⟨g, hg, hi⟩ := exists_linearIndependent_pair_of_gcdOne
    (sourceEvaluationSpan (F.factor i)) hgcd f hy hunit
  exact ⟨f, g, hle hf, hle hg, hi⟩

end StretchedLRFiniteness.Skeleton
