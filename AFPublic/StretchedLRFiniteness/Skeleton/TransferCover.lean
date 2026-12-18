/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PrimitiveTransfer
public import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleDetector
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalBoundaryPairStep
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalNoBoundaryCertificates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Removing fixed target divisors in degree transfer

For the P3 step of `reciprocal-theorem-1` we retain one covering level,
the coefficient and the target degree through every projection.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

/-- At positive level the complete weight space and the determinant
family give equivalent tests at every prime. -/
theorem coversRay_iff_levelCover {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}
    {m : ℕ} (hm : 0 < m) (τ : AIdx (m • a) b ≃ VIdx (m • a) b) :
    CoversRay τ (eulerWeightLeft a) ↔ EulerLevelCover ℂ a b m := by
  have hw : eulerWeightLeft (m • a) = m • coordLeftEulerWeight a := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, coordLeftEulerWeight_nsmul]
    exact congrArg (m • ·) (eulerWeightLeft_eq_coordLeftEulerWeight a)
  have hs := complete_target_span τ
  rw [hw] at hs
  rw [eulerWeightLeft_eq_coordLeftEulerWeight]
  constructor
  · intro h I hI n hn f hf hne
    let p : PrimeSpectrum (MvPolynomial (RepVar b) ℂ) := ⟨I, hI⟩
    have hp := h p
    rw [Moduli.mem_rayOpen_iff] at hp
    obtain ⟨U, hu⟩ := hp.mp ⟨n, hn, f, hf, hne⟩
    rw [← hs]
    exact ⟨_, Submodule.subset_span ⟨U, rfl⟩, hu⟩
  · intro h p
    rw [Moduli.mem_rayOpen_iff]
    constructor
    · rintro ⟨n, hn, f, hf, hne⟩
      obtain ⟨g, hg, hgn⟩ := h p.asIdeal p.isPrime n hn f hf hne
      rw [← hs] at hg
      by_contra! hno
      apply hgn
      have hle : Submodule.span ℂ (Set.range fun U => targetDeterminant τ U) ≤
          p.asIdeal.restrictScalars ℂ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨U, rfl⟩
        exact hno U
      exact hle hg
    · rintro ⟨U, hu⟩
      refine ⟨m, hm, _, ?_, hu⟩
      rw [← hs]
      exact Submodule.subset_span ⟨U, rfl⟩

/-- Above the smaller-coefficient bound we can project until the target
system has constant gcd. The source degree can only increase. -/
theorem exists_gcdOne_with_cover {D m : ℕ} (p : Pair) (M : FreshReductionState p)
    (hD : SmallerLRBound p.coeff D) (hlarge : D < p.sourceDegree)
    (hc : EulerLevelCover ℂ p.source p.target m) :
    ∃ q : Pair, FreshReductionState q ∧ Sincere q.source ∧ Sincere q.target ∧
      PrimitiveDimension q.target ∧ characterGcdOne q.target (eulerWeightLeft q.source) ∧
      q.coeff = p.coeff ∧ p.sourceDegree ≤ q.sourceDegree ∧ q.targetDegree = p.targetDegree ∧
      EulerLevelCover ℂ q.source q.target m := by
  classical
  generalize hn : Fintype.card p.quiver.Vertex = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  by_cases ht : Sincere p.target
  · have ha : Sincere p.source := by
      intro i
      exact Nat.pos_of_ne_zero (fun he => (ht i).ne' ((hs.zero_iff p.quiver.increasing i).mp he))
    have hp : PrimitiveDimension p.target := by
      by_contra h
      exact hlarge.not_ge (sourceDegree_le_of_nonprimitive_target p M.stable_negative
        (hasLRSubpairRealizations_of_allPositive p M.all_positive_lr) hD h)
    obtain ⟨x, hx⟩ := hs.2.2.2.1.exists_point
    obtain ⟨C⟩ := exists_numericalEulerCharacter p.quiver.increasing p.source p.target ha hp
      ⟨_, hx⟩
    by_cases hboundary : HasDivisorialComplement
        {B : CoordRep ℂ p.quiver.Vertex p.target | IsSemistable C.character B}
    · obtain ⟨f, hf, hmiss⟩ := hboundary
      obtain ⟨q, hq, hk, hu, hv, hcard, hcov⟩ :=
        exists_smaller_pair_with_cover_of_numerical_boundary p M ht hp C f hf hmiss
      obtain ⟨r, hr, h₁, h₂, h₃, hg, hrk, hrs, hrt, hrc⟩ :=
        ih _ (hcard.trans_eq hn) q hq (by rwa [hk]) (hlarge.trans_le hu) (hcov m hc) rfl
      exact ⟨r, hr, h₁, h₂, h₃, hg, hrk.trans hk, hu.trans hrs, hrt.trans hv, hrc⟩
    refine ⟨p, M, ha, ht, hp, ?_, rfl, le_rfl, rfl, hc⟩
    rw [eulerWeightLeft_eq_coordLeftEulerWeight]
    exact C.gcdOne_of_no_boundary p.quiver.increasing hs hboundary
  obtain ⟨v, hv⟩ := not_forall.mp ht
  have hb : p.target v = 0 := by lia
  have ha := (hs.zero_iff p.quiver.increasing v).mpr hb
  let q := deletePair p v
  have hq : FreshReductionState q :=
    ⟨(pair_isStableNegative_iff_shared q).mpr (hs.deleteVertex v ha hb),
      allPositivePairsHaveLRRealizations_deleteVertex M.all_positive_lr v⟩
  have hk : q.coeff = p.coeff := circ_deleteVertex v ha hb
  have hu : q.sourceDegree = p.sourceDegree :=
    congrArg Int.toNat (eulerDegree_deleteVertex p.source v ha)
  have hcard : Fintype.card q.quiver.Vertex < n := by
    change Fintype.card (DeletedVertex v) < n
    have := deleteVertex_card v
    lia
  obtain ⟨r, hr, h₁, h₂, h₃, hg, hrk, hrs, hrt, hrc⟩ :=
    ih _ hcard q hq (by rwa [hk]) (by rwa [hu]) (hc.deleteVertex v ha hb) rfl
  exact ⟨r, hr, h₁, h₂, h₃, hg, hrk.trans hk, hu.ge.trans hrs,
    hrt.trans (congrArg Int.toNat (eulerDegree_deleteVertex p.target v hb)), hrc⟩

/-- Remaining uniform generation problem for P3. Only reducible
determinants with no common target factor occur here. -/
@[expose] def BoundedTraceSpan : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D → ∀ d m : ℕ, 0 < m →
    ∃ N : ℕ, ∀ p : Pair, FreshReductionState p → Sincere p.source → Sincere p.target →
      PrimitiveDimension p.target → characterGcdOne p.target (eulerWeightLeft p.source) →
      ¬ p.DetIrreducible → p.coeff = k → p.targetDegree = d → D < p.sourceDegree →
      ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) →
        ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ SpansOppositeBlocks τ (traceWeightSpace τ n)

/-- After projection the determinant might have become irreducible.
In that case we apply the direct trace inequality instead. -/
theorem reducibleCoverBound_of_boundedTraceSpan (h : BoundedTraceSpan) : ReducibleCoverBound := by
  intro k D hk hD d m hm
  obtain ⟨N, hN⟩ := h k D hk hD d m hm
  obtain ⟨E, hE⟩ := source_bound_of_bounded_trace_span (k := k) (by lia) d m N hm
  obtain ⟨C, hC⟩ := source_degree_le_cover_power (k := k) (by lia) d
  refine ⟨max D (max E (C * m ^ d + 2)), ?_⟩
  intro p M _ _ _ _ hpk hpd _ τ hc
  by_cases hl : D < p.sourceDegree
  · obtain ⟨q, hq, ha, hb, hp, hg, hkq, hs, ht, hcov⟩ :=
      exists_gcdOne_with_cover p M (D := D) (by rwa [hpk]) hl
        ((coversRay_iff_levelCover hm τ).mp hc)
    have hqk := hkq.trans hpk
    have hqd := ht.trans hpd
    have hLR := hasLRSubpairRealizations_of_allPositive q hq.all_positive_lr
    obtain ⟨σ⟩ := exists_schofieldIndex_nsmul hq.stable_negative.1.1 m
    have hr := (coversRay_iff_levelCover hm σ).mpr hcov
    by_cases hi : q.DetIrreducible
    · have hu := hC q hq.stable_negative ha hb hp hqk hLR hi (by lia) m hm σ hr
      lia
    obtain ⟨n, hn, hnN, hspan⟩ := hN q hq ha hb hp hg hi hqk hqd (hl.trans_le hs) σ hr
    have hu := hE q hq.stable_negative hqk hqd.le ha hb hLR hg σ hr n hn hnN hspan
    lia
  lia

end StretchedLRFiniteness.Skeleton
