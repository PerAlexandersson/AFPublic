/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidualChain
public import AFPublic.StretchedLRFiniteness.Skeleton.GraphVelocities
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualStep
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualRays
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeLowerCoefficient
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PositiveLROpposite
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorResidual
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The residual pair at coefficient four

In an interior component the two extension families have rank at least two.
A further residual step would require an additional independent section.
Thus the residual coefficient is one and both residual LR dimensions vanish.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial LittlewoodRichardson

/-- At coefficient at most four, removing an interior common image
with positive residual pair leaves coefficient one. -/
theorem residual_circ_one_of_le_four (p : Pair) (hp : p.IsReduced) (hk : p.coeff ≤ 4)
    (a b c : p.quiver.Vertex → ℕ)
    (hs : p.source = a + b) (ht : p.target = b + c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0)
    (hres : IsPositivePair a c) : circ ℂ a c = 1 := by
  apply (circ_eq_one_iff_no_residual_step hres).mpr
  rintro ⟨u, w, _, H⟩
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
  have heval (x : RepVar p.source → ℂ) (y : RepVar p.target → ℂ) :
      ∑ i, eval x (B i).val * eval y (D i).val =
        eval (Sum.elim x y) (determinantPolynomial τ) := by
    rw [he, map_sum]
    simp only [map_mul, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hgen : Generically ℂ fun z ↦ eval z (determinantPolynomial τ) ≠ 0 :=
    ⟨_, determinantPolynomial_ne_zero_of_positive τ hp.1.1, fun _ h ↦ h⟩
  have hsound (x : RepVar p.source → ℂ) (y : RepVar p.target → ℂ)
      (h : ∑ i, eval x (B i).val * eval y (D i).val ≠ 0) :
      homSpace ((arrowCoords p.source p.source ℂ).symm x)
        ((arrowCoords p.target p.target ℂ).symm y) = ⊥ := by
    rw [heval] at h
    apply (schofieldDet_ne_zero_iff τ _ _).mp
    have hz : coords ((arrowCoords p.source p.source ℂ).symm x)
        ((arrowCoords p.target p.target ℂ).symm y) = Sum.elim x y :=
      LinearEquiv.apply_symm_apply (pairCoordsEquiv p.source p.target ℂ) (Sum.elim x y)
    rw [← hz, determinantPolynomial, eval_map] at h
    erw [schofieldDet_eq_aeval]
    exact h
  rcases p with ⟨Q, s, t⟩
  change Q.Vertex → ℕ at a b c
  change s = a + b at hs
  change t = b + c at ht
  subst s t
  have hfive := five_le_of_interior_residual (a := a) (b := b) (c := c)
    B D ha hb hc hab hbc hA hW hV hU hg hg' hp.1.1.1 hres.1 H
    (hgen.sum_elim.mono fun x hx ↦ hx.mono fun y hy ↦ by rwa [heval]) hsound
  rw [Fintype.card_fin] at hfive
  exact (by decide : ¬ 5 ≤ 4) (hfive.trans hk)

/-- In an interior component the residual pair is positive. At coefficient
four both of its LR dimensions vanish, for every realization. -/
@[expose] def InteriorResidualPair (p : Pair) : Prop :=
  InteriorMixedComponent p ∧ ∃ a b c : p.quiver.Vertex → ℕ,
    p.source = a + b ∧ p.target = b + c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
    genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧ IsPositivePair a c ∧
    (p.coeff ≤ 4 → circ ℂ a c = 1 ∧ ∀ T, LRRealization ⟨p.quiver, a, c⟩ T →
      lrDim T.lam T.mu T.nu = 0 ∧ lrDim T.lam.transpose T.mu.transpose T.nu.transpose = 0)

theorem interiorResidualPair_of_interior {p : Pair} (hp : p.IsReduced)
    (hi : InteriorMixedComponent p) : InteriorResidualPair p := by
  refine ⟨hi, ?_⟩
  obtain ⟨_, _, b, hf, _, _, hs, ht, ha, hb, hc, hab, hbc, hcl⟩ := hi
  have hr := residual_positive_of_rank_closure hp.1.1 hs ht hb hab hbc hf hcl
  have h₁ : p.source = p.source - b + b :=
    funext fun i ↦ (Nat.sub_add_cancel (hs i)).symm
  have h₂ : p.target = b + (p.target - b) :=
    funext fun i ↦ (Nat.add_sub_of_le (ht i)).symm
  refine ⟨_, b, _, h₁, h₂, ha, hb, hc, hab, hbc, hr, fun hk ↦ ?_⟩
  have he := residual_circ_one_of_le_four p hp hk _ _ _ h₁ h₂ ha hb hc hab hbc hr
  refine ⟨he, fun T hT ↦ ?_⟩
  have hc' : Pair.coeff ⟨p.quiver, p.source - b, p.target - b⟩ = 1 := he
  obtain ⟨hl, hu⟩ := lrDegrees_le_of_smaller smallerLRBound_two_zero_affine
    (hc' ▸ Nat.zero_lt_one) (hc' ▸ Nat.one_lt_two) hT
  exact ⟨Nat.eq_zero_of_le_zero hl, Nat.eq_zero_of_le_zero hu⟩

/-- The subpair dictionary is available in both orientations. -/
theorem HasLRSubpairRealizations.reciprocal {p : Pair} (h : HasLRSubpairRealizations p) :
    HasLRSubpairRealizations (reciprocalPair p) := by
  apply hasLRSubpairRealizations_of_allPositive
  apply Reduction.allPositivePairsHaveLRRealizations_opposite p.quiver.increasing
  intro a b he hh
  obtain ⟨T, hT⟩ := h a b ⟨he, hh⟩
  exact ⟨T.lam, T.mu, T.nu, hT⟩

/-- At coefficient four, if both degrees exceed ten, there is an
interior component with a coefficient-one residual pair. -/
theorem residual_one_of_large_degrees_four (p : Pair) (hp : p.IsReduced) (hk : p.coeff = 4)
    (hLR : HasLRSubpairRealizations p) (hd : 10 < min p.sourceDegree p.targetDegree) :
    ∃ q : Pair, (q = p ∨ q = reciprocalPair p) ∧ InteriorMixedComponent q ∧
      ∃ a b c : q.quiver.Vertex → ℕ, q.source = a + b ∧ q.target = b + c ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧
      IsPositivePair a c ∧ circ ℂ a c = 1 ∧ ∃ T, LRRealization ⟨q.quiver, a, c⟩ T ∧
        lrDim T.lam T.mu T.nu = 0 ∧ lrDim T.lam.transpose T.mu.transpose T.nu.transpose = 0 := by
  obtain ⟨q, hq, hr, hc, hl, hi⟩ :
      ∃ q : Pair, (q = p ∨ q = reciprocalPair p) ∧ q.IsReduced ∧ q.coeff = 4 ∧
        HasLRSubpairRealizations q ∧ InteriorMixedComponent q := by
    rcases interior_of_large_degrees p hp (by rw [hk]; exact hd) with hi | hi
    · exact ⟨p, .inl rfl, hp, hk, hLR, hi⟩
    · exact ⟨_, .inr rfl, reciprocalPair_reduced p hp, (reciprocalPair_coeff p).trans hk,
        hLR.reciprocal, hi⟩
  obtain ⟨_, a, b, c, hs, ht, ha, hb, hne, hab, hbc, hp', hsmall⟩ :=
    interiorResidualPair_of_interior hr hi
  obtain ⟨T, hT⟩ := hl a c hp'
  obtain ⟨hone, hz⟩ := hsmall hc.le
  exact ⟨q, hq, hi, a, b, c, hs, ht, ha, hb, hne, hab, hbc, hp', hone, T, hT, hz T hT⟩

end StretchedLRFiniteness.Skeleton
