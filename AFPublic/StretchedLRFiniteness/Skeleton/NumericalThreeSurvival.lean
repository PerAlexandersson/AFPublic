/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ComplexSourceChart
public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourceBound
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDerivativeSpan
import AFPublic.StretchedLRFiniteness.Skeleton.DominantFactorization
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # At coefficient three any survival scale suffices -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson

/-- At fixed positive coefficient and bounded dimension the lattice growth
constant can be chosen uniformly, simultaneously at all positive scales. -/
theorem uniform_lrStretch_growth {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ C : ℕ, ∀ lam μ ν : YoungDiagram, lrStretch lam μ ν 1 = k →
      lrDim lam μ ν ≤ d →
      ∀ n : ℕ, 1 ≤ n → lrStretch lam μ ν n ≤ C * n ^ d := by
  classical
  let S := {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
    (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k ∧ lrDim lam μ ν ≤ d}
  have hf : S.Finite := finite_lrStretch_of_lrDim_le' hk d
  have hc : ∀ f : S, ∃ C : ℕ, ∀ n : ℕ+, f.val n ≤ C * (n : ℕ) ^ d := by
    rintro ⟨f, lam, μ, ν, rfl, _, hd⟩
    obtain ⟨C, hC⟩ := (lrPolytopeAt (lrRank lam μ ν) lam μ ν).ehrhart_le
    refine ⟨C, fun n => ?_⟩
    have he := ehrhart_lrPolytopeAt (r := lrRank lam μ ν)
      (lam := lam) (μ := μ) (ν := ν) (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) n.pos
    exact he.ge.trans ((hC _ n.pos).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right n.pos hd)))
  choose C hC using hc
  let _ := hf.fintype
  refine ⟨Finset.univ.sup C, fun lam μ ν h hd n hn => ?_⟩
  let f : S := ⟨fun n => lrStretch lam μ ν n, lam, μ, ν, rfl, h, hd⟩
  exact (hC f ⟨n, hn⟩).trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ f)))

/-- The survival condition asks for some scale at each reduced endpoint
where the coefficient-three minimum bound controls the target alone. -/
@[expose] def CoefficientThreeSurvival : Prop :=
  ∀ p : Pair, p.IsReduced → p.coeff = 3 → HasLRSubpairRealizations p →
    TwoSidedNumericalTerminalCertificate p → 2 < p.sourceDegree → p.targetDegree = 2 →
    ∃ (m : ℕ) (_ : 0 < m)
        (τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target),
      SourceExtSurvival τ

/-- Reciprocal stretching with the degree controlled by the stable target. -/
theorem exists_reciprocal_stretch {k d : ℕ} (p : Pair)
    (hp : p.IsStableNegative) (hk : p.coeff = k)
    (hLR : HasLRSubpairRealizations p) (ht : p.targetDegree ≤ d) :
    ∃ lam μ ν : YoungDiagram, lrStretch lam μ ν 1 = k ∧ lrDim lam μ ν ≤ d ∧
      ∀ n : ℕ, 1 ≤ n → lrStretch lam μ ν n = circ ℂ (n • p.source) p.target := by
  classical
  obtain ⟨T, _, hT⟩ := hLR _ _ hp.1
  have hr : ReciprocalLRRealization p.source p.target T.lam T.mu T.nu := hT
  have h := (pair_isStableNegative_iff_shared p).mp hp
  obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
  have hw : coordLeftEulerWeight p.source = leftEulerWeight p.source :=
    funext fun i => coordLeftEulerWeight_eq_eulerForm p.source i
  rw [hw] at hx
  have hd := stable_reciprocal_lrDim_eq_eulerDegree_of_algebraicallyClosedSincere
    Spanning.algebraicallyClosedSincereSpanningInput p.quiver.increasing ⟨_, hx⟩ hr
  refine ⟨_, _, _, ?_, ?_, hr⟩
  · rw [hr 1 le_rfl, one_smul]
    exact hk
  · have he := congrArg Int.toNat hd
    rw [Int.toNat_natCast] at he
    exact he.le.trans ht

private theorem bound_of_quadratic {m C x y : ℕ} {e : ℤ} (hm : 0 < m)
    (hb : (m : ℤ) ^ 2 * (e - 1) + 2 * (x : ℤ) ≤ (y : ℤ) + 1)
    (hu : y ≤ C * (2 * m) ^ 2) : e.toNat ≤ 4 * C + 2 := by
  have hy : (y : ℤ) ≤ (C : ℤ) * (2 * (m : ℤ)) ^ 2 := by exact_mod_cast hu
  have hm' : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have he : e - 1 ≤ 4 * (C : ℤ) + 1 := by
    apply le_of_mul_le_mul_left _ hm'
    calc
      _ ≤ (y : ℤ) + 1 := by lia
      _ ≤ (C : ℤ) * (2 * (m : ℤ)) ^ 2 + (m : ℤ) ^ 2 := by lia
      _ = _ := by ring
  lia

/-- At three the quadratic growth estimate cancels the scale in (8.2).
Thus qualitative survival already gives a uniform source bound. -/
theorem source_bound_three_of_survival (hs : CoefficientThreeSurvival) :
    ∃ B : ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = 3 →
      p.toPair.targetDegree = 2 → p.toPair.sourceDegree ≤ B := by
  obtain ⟨C, hC⟩ := uniform_lrStretch_growth (k := 3) (by decide) 2
  refine ⟨4 * C + 2, fun p hp hk ht => ?_⟩
  by_contra hn
  have hs' : 1 < p.toPair.sourceDegree := by lia
  have ht' : 1 < p.toPair.targetDegree := by lia
  have hstep := freshAlgebraicStep_twoSidedNumerical_explicit 3 1 smallerLRBound_three_one
  rw [numericalReductionThreshold_three_one] at hstep
  let M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  obtain ⟨q, hqk, hq, hLR, hsq, htq, ⟨N⟩⟩ :=
    finishFreshAlgebraicReduction hstep p.toPair M hk hs' ht'
  have hmin := reduced_coefficient_three_minDegree q hq hqk
  have hsq' : 2 < q.sourceDegree := by lia
  have htq' : q.targetDegree = 2 := by lia
  obtain ⟨lam, μ, ν, hv, hd, hr⟩ := exists_reciprocal_stretch q hq.1 hqk hLR htq'.le
  obtain ⟨m, hm, τm, hsurv⟩ := hs q hq hqk hLR N hsq' htq'
  obtain ⟨τ, hi⟩ := detIrreducible_of_reduced_small_coefficient q hq hqk.le
  have hb := source_degree_trace_bound τ hq.1.2.2.2.1 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hi m hm τm
    hsurv
  have hu := hC lam μ ν hv hd (2 * m) (by lia)
  rw [hr (2 * m) (by lia)] at hu
  have hdq : q.sourceDegree ≤ 4 * C + 2 := bound_of_quadratic hm hb hu
  lia

/-- Vanishing on the actual ray cover would also suffice at
three. The original Euler character is retained when the source scales. -/
@[expose] def CoefficientThreeRayVanishing : Prop :=
  ∀ p : Pair, p.IsReduced → p.coeff = 3 → HasLRSubpairRealizations p →
    TwoSidedNumericalTerminalCertificate p → 2 < p.sourceDegree → p.targetDegree = 2 →
    ∀ m : ℕ, 0 < m →
      ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) →
          SourceSplittingVanishing τ Sum.inl Sum.inr ∧
          SourceSplittingVanishing τ Sum.inr Sum.inl

/-- Select a common level separately for each pair and apply affine
reflection after descending the local splittings in both orientations. -/
theorem coefficientThreeSurvival_of_ray_vanishing (hv : CoefficientThreeRayVanishing) :
    CoefficientThreeSurvival := by
  intro p hp hk hLR N hs ht
  obtain ⟨m, hm, τm, hc⟩ := exists_determinant_ray_cover hp
  obtain ⟨h, h'⟩ := hv p hp hk hLR N hs ht m hm τm hc
  obtain ⟨τ, _⟩ := detIrreducible_of_reduced_small_coefficient p hp hk.le
  exact ⟨m, hm, τm, sourceExtSurvival_of_splittingVanishing τ hp m hm τm h h'⟩

/-- Concrete complex charts at one covering level of each required pair.
The scale may depend on the pair. -/
@[expose] def CoefficientThreeCharts : Prop :=
  ∀ p : Pair, p.IsReduced → p.coeff = 3 → HasLRSubpairRealizations p →
    TwoSidedNumericalTerminalCertificate p → 2 < p.sourceDegree → p.targetDegree = 2 →
    ∃ (m : ℕ) (_ : 0 < m)
        (τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target),
      CoversRay τ (eulerWeightLeft p.source) ∧ SourceChartData τ (eulerWeightLeft p.source)

/-- The complex charts supply survival in both orientations over the
two-source field. -/
theorem coefficientThreeSurvival_of_charts (hd : CoefficientThreeCharts) :
    CoefficientThreeSurvival := by
  intro p hp hk hLR N hs ht
  obtain ⟨m, hm, τm, hc, h⟩ := hd p hp hk hLR N hs ht
  obtain ⟨τ, _⟩ := detIrreducible_of_reduced_small_coefficient p hp hk.le
  exact ⟨m, hm, τm, sourceExtSurvival_of_complexChartData τ hp m hm τm hc h⟩

/-- The determinant cover and the split slices give the required charts. -/
theorem coefficientThreeCharts : CoefficientThreeCharts := by
  intro p hp _ _ _ _ _
  obtain ⟨m, hm, τm, hc⟩ := exists_determinant_ray_cover hp
  exact ⟨m, hm, τm, hc, sourceChartData_nsmul m hm τm⟩

/-- Uniform transfer at coefficient three in the remaining target-degree-two case. -/
theorem source_bound_three :
    ∃ B : ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = 3 →
      p.toPair.targetDegree = 2 → p.toPair.sourceDegree ≤ B :=
  source_bound_three_of_survival (coefficientThreeSurvival_of_charts coefficientThreeCharts)

/-- For reciprocal degree at most `2 + d` the cost of the covering
scale in the trace bound is at most its `d`th power. -/
theorem source_degree_le_cover_power {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ C : ℕ, ∀ p : Pair, p.IsStableNegative → Sincere p.source → Sincere p.target →
      PrimitiveDimension p.target → p.coeff = k → HasLRSubpairRealizations p →
      p.DetIrreducible → p.targetDegree ≤ 2 + d →
      ∀ m : ℕ, 0 < m →
      ∀ τm : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τm (eulerWeightLeft p.source) → p.sourceDegree ≤ C * m ^ d + 2 := by
  obtain ⟨C, hC⟩ := uniform_lrStretch_growth hk (2 + d)
  refine ⟨4 * (C * 2 ^ d), ?_⟩
  rintro p hp ha htgt hprim hpk hLR ⟨τ, hi⟩ ht m hm τm hc
  obtain ⟨lam, μ, ν, hv, hd, hr⟩ := exists_reciprocal_stretch p hp hpk hLR ht
  have hb := source_degree_trace_bound τ hp.2.2.2.1 ha htgt hprim hi m hm τm
    (sourceExtSurvival_of_irreducible_cover τ ha htgt hprim hi m hm τm hc)
  have hu := hC lam μ ν hv hd (2 * m) (by lia)
  rw [hr (2 * m) (by lia), pow_add, mul_pow 2 m d,
    show C * ((2 * m) ^ 2 * (2 ^ d * m ^ d)) =
      (C * 2 ^ d * m ^ d) * (2 * m) ^ 2 by ring] at hu
  rw [mul_assoc 4]
  exact bound_of_quadratic hm hb hu

/-- Uniform degree transfer at reciprocal degree two on the irreducible
reduced branch for every positive coefficient. -/
theorem source_bound_of_quadratic_target {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ p : Pair, p.IsReduced → p.coeff = k → HasLRSubpairRealizations p →
      p.DetIrreducible → p.targetDegree ≤ 2 → p.sourceDegree ≤ B := by
  obtain ⟨C, hC⟩ := source_degree_le_cover_power hk 0
  refine ⟨C + 2, fun p hp hpk hLR hi ht => ?_⟩
  obtain ⟨m, hm, τm, hc⟩ := exists_determinant_ray_cover hp
  simpa using hC p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1 hpk hLR hi ht m hm τm hc

/-- In particular, dominance on the source suffices in place of
irreducibility. The source and target dimensions need not be comparable. -/
theorem source_bound_of_dominant_quadratic_target {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ p : Pair, p.IsReduced → p.coeff = k → HasLRSubpairRealizations p →
      SourceUnitDominant p → p.targetDegree ≤ 2 → p.sourceDegree ≤ B := by
  obtain ⟨B, hB⟩ := source_bound_of_quadratic_target hk
  exact ⟨B, fun p hp hpk hLR hd => hB p hp hpk hLR (detIrreducible_of_sourceUnitDominant p hp hd)⟩

end StretchedLRFiniteness.Skeleton
