/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ProfileReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmProfileCovers
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalTree
import all AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalMonotoneProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Terminal source bounds from the reduced minimum alone

For `core-completion-of-the-argument`, apply the minimum bound *after*
both fixed systems have been removed. The surviving target profile is
then among the bounded-dimensional profiles covered on the original
three arms. Thus the pole argument applies without a P3 hypothesis.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson

private theorem target_profile (q : Pair) (M : FreshReductionState q)
    {k d : ℕ} (hk : q.coeff = k) (ht : q.targetDegree ≤ d) :
    ∃ i ≤ d, LRProfile k i (fun n => circ ℂ (n • q.source) q.target) := by
  obtain ⟨lam, μ, ν, hv, hl, hf⟩ := exists_reciprocal_stretch q M.stable_negative hk
    (hasLRSubpairRealizations_of_allPositive q M.all_positive_lr) ht
  exact ⟨_, hl, lam, μ, ν, hv, rfl, hf⟩

private theorem cover_of_profile (q : Pair) (M : FreshReductionState q) {k i m : ℕ}
    (hf : LRProfile k i (fun n => circ ℂ (n • q.source) q.target))
    (h : EulerProfileCovers ℂ q.quiver.Vertex (LRProfile k i) m) :
    EulerLevelCover ℂ q.source q.target m := by
  apply (h q.source q.target M.stable_negative.1.1).2 _ hf
  intro n _
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul M.stable_negative.1.1 n
  have hw : coordLeftEulerWeight (n • q.source) = n • coordLeftEulerWeight q.source := by
    rw [coordLeftEulerWeight_nsmul]
    exact congrArg (n • ·) (eulerWeightLeft_eq_coordLeftEulerWeight q.source)
  rw [← hw, ← eulerWeightLeft_eq_coordLeftEulerWeight]
  exact target_finrank_eq_circ τ

/-- Uniform degree transfer at a descendant of the three arms. The bound
uses the final target degree and allows any number of intermediate projections. -/
theorem source_bound_of_profile_descent {k : ℕ} (hk : 1 ≤ k) (T : ℕ) :
    ∃ E : ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative →
      ∀ q : Pair, FreshReductionState q → PreservesProfiles p.toPair q →
      Sincere q.source → Sincere q.target → unitGcdOne q.source q.target →
      characterGcdOne q.target (eulerWeightLeft q.source) → q.coeff = k →
      q.targetDegree ≤ T → q.sourceDegree ≤ E := by
  let m := lrSubtractionLevel T
  have hm : 0 < m := lrSubtractionLevel_pos T
  obtain ⟨E, hE⟩ := source_bound_of_bilateral_gcdOne hk T m hm
  refine ⟨E, ?_⟩
  intro p hp q M hdesc ha hb hu hv hqk ht
  have hd := hp.2.2.2.1
  change 1 < 1 - eulerForm (ThreeArm p.width) (fun v => (p.source v : ℤ))
    (fun v => (p.source v : ℤ)) at hd
  have hw := width_pos_of_selfEuler_neg p.source (by lia)
  obtain ⟨i, hi, hf⟩ := target_profile q M hqk ht
  have hc := threeArm_profileCovers_of_dim_le hk hi p.width hw
  have hcov := cover_of_profile q M hf (hdesc _ _ hc)
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul M.stable_negative.1.1 m
  exact hE q M.stable_negative hqk ht ha hb
    (hasLRSubpairRealizations_of_allPositive q M.all_positive_lr) hu hv τ
    ((coversRay_iff_levelCover hm τ).mpr hcov)

/-- The same reduced minimum estimate suffices at every positive coefficient.
A reduced pair has coefficient at least three, and at three the connecting
minors give the bound two. See `core-completion-of-the-argument`. -/
theorem ReducedMinDegreeBoundAboveThree.all (hM : ReducedMinDegreeBoundAboveThree)
    (k D : ℕ) (hD : SmallerLRBound k D) :
    ∃ C : ℕ, ∀ q : Pair, q.IsReduced → q.coeff = k → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → min q.sourceDegree q.targetDegree ≤ C := by
  by_cases h : 4 ≤ k
  · exact hM k D h hD
  refine ⟨2, fun q hq hqk _ _ => ?_⟩
  have := three_le_coeff_of_reduced q hq
  exact reduced_coefficient_three_minDegree q hq (by lia)

/-- Both degrees can increase under projection, so we apply the minimum bound last. -/
theorem terminalBound_of_reduced_min (hM : ReducedMinDegreeBoundAboveThree)
    (k D : ℕ) (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ B, TerminalSourceDegreeBound k B := by
  obtain ⟨C, hC⟩ := hM.all k D hD
  let R := numericalReductionThreshold k D
  let T := max C R
  obtain ⟨E, hE⟩ := source_bound_of_profile_descent hk T
  refine ⟨max D (max T E), ?_⟩
  intro p hp hpk
  by_contra! hlarge
  have M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  have h₀ : max D (numericalReductionThreshold p.toPair.coeff D) < p.toPair.sourceDegree := by
    rw [hpk]
    change max D R < _
    unfold T at hlarge
    lia
  obtain ⟨q, hq, ha, hb, hu, hv, hkq, hs, _, hc⟩ :=
    exists_bilateral_gcdOne_with_profiles p.toPair M (by rwa [hpk]) h₀
  have hqk := hkq.trans hpk
  have ht : q.targetDegree ≤ T := by
    by_contra! ht
    unfold T at ht hlarge
    obtain ⟨r, hrk, hr, hLR, h₁, h₂, ⟨N⟩⟩ := finishFreshAlgebraicReduction
      (freshAlgebraicStep_twoSidedNumerical_explicit k D hD) q hq hqk
      (show R < q.sourceDegree by lia) (show R < q.targetDegree by lia)
    have := hC r hr hrk hLR N
    lia
  have := hE p hp q hq hc ha hb hu hv hqk ht
  lia

end StretchedLRFiniteness.Skeleton
