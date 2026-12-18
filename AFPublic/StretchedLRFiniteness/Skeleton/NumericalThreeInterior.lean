/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # No interior type for reduced pairs of coefficient at most three -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace

/-- A nonzero common image with both generic Ext vanishings forces three
sections at an endpoint and four in the interior. -/
theorem coeff_bounds_of_reduced_common_image (p : Pair) (hp : p.IsReduced)
    (a b c : p.quiver.Vertex → ℕ)
    (hs : p.source = a + b) (ht : p.target = b + c)
    (hb : b ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0) :
    (a ≠ 0 ∨ c ≠ 0 → 3 ≤ p.coeff) ∧ (a ≠ 0 → c ≠ 0 → 4 ≤ p.coeff) := by
  let τ := positivePairIndexing hp.1.1
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  obtain ⟨B, D, he⟩ := MvPolynomial.exists_evaluation_bases (determinantPolynomial τ)
    ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
    ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  have hV := semiInvariants_ne_bot_of_genericHom_eq_zero τ hp.1.1.2
  have hU : semiInvariants ℂ p.target (eulerWeightLeft p.source) ≠ ⊥ := by
    intro hz
    apply determinantPolynomial_ne_zero_of_positive τ hp.1.1
    rw [he]
    apply Finset.sum_eq_zero
    intro i _
    have hi : (D i).val = 0 := hz.le (D i).property
    rw [hi, map_zero, mul_zero]
  obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
  obtain ⟨y, hy⟩ := hp.1.2.2.1.exists_point
  have hA := Reduction.isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.1.1 hx.1 hx.2
  have hW := Reduction.isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.2.1.1 hy.1 hy.2
  have hg := hp.2.2.2.2.2.1
  have hg' := hp.2.2.2.2.2.2.2.1
  clear hx hy hl hr
  rcases p with ⟨Q, s, t⟩
  change Q.Vertex → ℕ at a b c
  change s = a + b at hs
  change t = b + c at ht
  subst s t
  constructor
  · intro hproper
    have hthree := three_le_card_of_common_image (a := a) (b := b) (c := c)
      B D τ he hb hproper hab hbc hA hW hV hU hg hg'
    rw [Fintype.card_fin] at hthree
    exact hthree
  · intro ha hc
    have hfour := four_le_card_of_interior_determinant (a := a) (b := b) (c := c)
      B D τ he ha hb hc hab hbc hA hW hV hU hg hg'
    rw [Fintype.card_fin] at hfour
    exact hfour

/-- An interior type with both generic Ext vanishings forces the actual
circle coefficient to be at least four. -/
theorem four_le_coeff_of_reduced_interior (p : Pair) (hp : p.IsReduced)
    (a b c : p.quiver.Vertex → ℕ)
    (hs : p.source = a + b) (ht : p.target = b + c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0) :
    4 ≤ p.coeff := by
  exact (coeff_bounds_of_reduced_common_image p hp a b c hs ht hb hab hbc).2 ha hc

/-- At small coefficient every such nonzero middle type is injective or surjective. -/
theorem no_interior_of_reduced_small_coefficient (p : Pair) (hp : p.IsReduced)
    (hk : p.coeff ≤ 3) (a b c : p.quiver.Vertex → ℕ)
    (hs : p.source = a + b) (ht : p.target = b + c) (hb : b ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0) :
    a = 0 ∨ c = 0 := by
  by_contra! h
  have := four_le_coeff_of_reduced_interior p hp a b c hs ht h.1 hb h.2 hab hbc
  lia

end StretchedLRFiniteness.Skeleton
