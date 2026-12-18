/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeReduction
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmDegreeTransfer
public import AFPublic.StretchedLRFiniteness.Skeleton.FreshSupportDeletion
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalTree
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeDegreeCertificates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayMultiplicity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Primitive targets in the terminal degree bound

For P3 in the induction of `reciprocal-theorem-1`, dividing the target
decreases the coefficient while preserving the source stability condition.
Deleting a common zero preserves the entire system of leading lifts.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson

private theorem target_stable (p : Pair) (hp : p.IsStableNegative) :
    ∃ B : CoordRep ℂ p.quiver.Vertex p.target, IsDimensionStable (leftEulerWeight p.source) B := by
  classical
  obtain ⟨B, hB⟩ := ((pair_isStableNegative_iff_shared p).mp hp).2.2.2.1.exists_point
  have hw : coordLeftEulerWeight p.source = leftEulerWeight p.source :=
    funext fun i => coordLeftEulerWeight_eq_eulerForm p.source i
  exact ⟨_, hw ▸ hB⟩

/-- A nonprimitive target already satisfies the smaller-coefficient bound on
the *source* degree, with no restriction on the reciprocal degree. -/
theorem sourceDegree_le_of_nonprimitive_target (p : Pair) (hp : p.IsStableNegative)
    (hl : HasLRSubpairRealizations p) {D : ℕ} (hD : SmallerLRBound p.coeff D)
    (h : ¬ PrimitiveDimension p.target) : p.sourceDegree ≤ D := by
  classical
  have ht := target_stable p hp
  have hneg := hp.2.2.2.2
  unfold srcDeg at hneg
  have hlarge := circ_two_le_of_stable_negative_target p.quiver.increasing ht (by lia)
  have hnz : p.target ≠ 0 := by
    intro hz
    simp [hz, eulerForm] at hneg
  obtain ⟨n, hn⟩ := not_forall.mp (fun f => h ⟨hnz, f⟩)
  obtain ⟨⟨c, he⟩, hn⟩ := not_imp.mp hn
  have hn0 : n ≠ 0 := by
    intro h0
    exact hnz (by simpa [h0] using he)
  rw [he] at ht hlarge
  obtain ⟨B, hB⟩ := exists_stable_of_stable_nsmul (by lia : 0 < n) ht
  have hpos := circ_pos_of_stable
    (Spanning.determinantalSpanning_charZero_of_acyclic p.source p.quiver.increasing) B hB
  have hdrop := (circ_divisor_strict_drop p.quiver.increasing
    (Spanning.determinantalSpanning_charZero_of_acyclic p.source p.quiver.increasing)
    (by lia : 2 ≤ n) hpos hlarge).2.1
  obtain ⟨T, hr, _⟩ := hl p.source c (euler_hom_eq_zero_of_stable B hB)
  obtain ⟨A, hA⟩ := ((pair_isStableNegative_iff_shared p).mp hp).2.2.1.exists_point
  rw [he, eulerWeightRight_nsmul] at hA
  have hs := (isDimensionStable_nsmul_character_iff _ _ (by lia : 0 < n)).mp hA
  have hd := source_lrDim_eq_eulerDegree_of_stable (T := T)
    Spanning.algebraicallyClosedSincereSpanningInput p.quiver.increasing ⟨_, hs⟩ hr
  have hu : lrStretch T.lam T.mu T.nu 1 = circ ℂ p.source c := by
    have hh : lrStretch T.lam T.mu T.nu 1 = circ ℂ p.source (1 • c) := hr 1 le_rfl
    rwa [one_smul] at hh
  have hlower : lrStretch T.lam T.mu T.nu 1 < p.coeff := by
    change _ < circ ℂ p.source p.target
    rwa [hu, he]
  have hd' := congrArg Int.toNat hd
  rw [Int.toNat_natCast] at hd'
  exact hd'.symm.le.trans (hD T (by rwa [hu]) hlower)

/-- A common zero can be deleted without changing the LR triple,
its pattern code or any leading exponent. -/
theorem TargetLeadingLifts.deleteVertex {p : Pair} {B : ℕ} (h : TargetLeadingLifts p B)
    (v : p.quiver.Vertex) (ha : p.source v = 0) (hb : p.target v = 0) :
    TargetLeadingLifts (deletePair p v) B := by
  classical
  obtain ⟨T, ht, r, h₁, h₂, h₃, ⟨D⟩⟩ := h
  let q := deletePair p v
  have hr : LRRealization q T := by
    constructor
    · intro n hn
      have hz : (n • p.target) v = 0 := by simp [hb]
      exact (ht.1 n hn).trans (circ_deleteVertex v ha hz).symm
    · intro n hn
      have hz : (n • p.source) v = 0 := by simp [ha]
      exact (ht.2 n hn).trans (circ_deleteVertex v hz hb).symm
  let e := MvPolynomial.renameEquiv ℂ (deleteRepVarEquiv p.target v hb)
  refine ⟨T, hr, r, h₁, h₂, h₃, ⟨⟨D.σ, D.φ.comp e.toAlgHom, D.order, D.code, D.inj, D.add,
    ?_⟩⟩⟩
  intro n hn hB x hx
  obtain ⟨f, hf, h0, hd⟩ := D.lift n hn hB x hx
  have hw : n • eulerWeightLeft q.source =
      fun i : DeletedVertex v => (n • eulerWeightLeft p.source) i.val := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, eulerWeightLeft_eq_coordLeftEulerWeight]
    funext i
    exact congrArg (n • ·) (coordLeftEulerWeight_deleteVertex p.source v ha i)
  refine ⟨e.symm f, ?_, ?_⟩
  · rw [hw]
    apply (deletePolynomial_mem_iff v hb _ (e.symm f)).mp
    change e (e.symm f) ∈ _
    rwa [e.apply_symm_apply]
  · change D.φ (e (e.symm f)) ≠ 0 ∧ D.order.degree (D.φ (e (e.symm f))) = _
    rw [e.apply_symm_apply]
    exact ⟨h0, hd⟩

/-- Discard common zeros before deciding whether the determinant splits. -/
theorem exists_sincere_of_leading_lifts (p : Pair) (M : FreshReductionState p)
    (h : ∀ B, TargetLeadingLifts p B) :
    ∃ q : Pair, FreshReductionState q ∧ Sincere q.source ∧ Sincere q.target ∧
      q.coeff = p.coeff ∧ q.sourceDegree = p.sourceDegree ∧
      q.targetDegree = p.targetDegree ∧ ∀ B, TargetLeadingLifts q B := by
  classical
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  by_cases ht : Sincere p.target
  · have ha : Sincere p.source := by
      intro i
      exact Nat.pos_of_ne_zero (fun he => (ht i).ne' ((hs.zero_iff p.quiver.increasing i).mp he))
    exact ⟨p, M, ha, ht, rfl, rfl, rfl, h⟩
  obtain ⟨v, hv⟩ := not_forall.mp ht
  have hb : p.target v = 0 := by lia
  have ha := (hs.zero_iff p.quiver.increasing v).mpr hb
  let q := deletePair p v
  have hq : FreshReductionState q :=
    ⟨(pair_isStableNegative_iff_shared q).mpr (hs.deleteVertex v ha hb),
      allPositivePairsHaveLRRealizations_deleteVertex M.all_positive_lr v⟩
  obtain ⟨r, hr, h₁, h₂, hc, h₃, h₄, hl⟩ :=
    exists_sincere_of_leading_lifts q hq (fun B => (h B).deleteVertex v ha hb)
  exact ⟨r, hr, h₁, h₂, hc.trans (circ_deleteVertex v ha hb),
    h₃.trans (congrArg Int.toNat (eulerDegree_deleteVertex p.source v ha)),
    h₄.trans (congrArg Int.toNat (eulerDegree_deleteVertex p.target v hb)), hl⟩
termination_by Fintype.card p.quiver.Vertex
decreasing_by
  classical
  change Fintype.card (DeletedVertex v) < Fintype.card p.quiver.Vertex
  have := deleteVertex_card v
  lia

/-- In the coefficient induction, an unbounded source at fixed target degree
can only come from sincere pairs with primitive target and reducible determinant.
The covering scale is chosen before the pair. -/
theorem degreeTransfer_or_reducible_cover {k D : ℕ} (hk : 1 ≤ k)
    (hD : SmallerLRBound k D) (d : ℕ) :
    ∃ C m : ℕ, 0 < m ∧ ∀ p : ThreeArmPair, p.toPair.IsStableNegative →
      p.toPair.coeff = k → p.toPair.targetDegree = d → C < p.toPair.sourceDegree →
      ∃ q : Pair, FreshReductionState q ∧ Sincere q.source ∧ Sincere q.target ∧
        PrimitiveDimension q.target ∧ ¬ q.DetIrreducible ∧ q.coeff = k ∧
        q.sourceDegree = p.toPair.sourceDegree ∧ q.targetDegree = d ∧
        (∀ B, TargetLeadingLifts q B) ∧
        ∃ τ : AIdx (m • q.source) q.target ≃ VIdx (m • q.source) q.target,
          CoversRay τ (eulerWeightLeft q.source) := by
  obtain ⟨m, B, hm, _, hc⟩ := exists_uniform_cover_of_leading_lifts hk d
  obtain ⟨N, C, hC⟩ := source_bound_of_leading_lifts hk d
  refine ⟨max C D, m, hm, ?_⟩
  intro p hp hpk ht hs
  have M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  obtain ⟨q, hq, ha, hb, hqk, hqs, hqt, hl⟩ :=
    exists_sincere_of_leading_lifts p.toPair M (targetLeadingLifts_threeArm p hp (by lia))
  have hkq := hqk.trans hpk
  have hdq := hqt.trans ht
  have hLR := hasLRSubpairRealizations_of_allPositive q hq.all_positive_lr
  have hprim : PrimitiveDimension q.target := by
    by_contra hn
    have hu := sourceDegree_le_of_nonprimitive_target q hq.stable_negative hLR
      (show SmallerLRBound q.coeff D by rwa [hkq]) hn
    lia
  have hi : ¬ q.DetIrreducible := by
    intro hi
    have hu := hC q hq.stable_negative ha hb hprim hkq hLR hi hdq.le (hl N)
    lia
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul hq.stable_negative.1.1 m
  exact ⟨q, hq, ha, hb, hprim, hi, hkq, hqs, hdq, hl, τ,
    hc q hq.stable_negative hkq hdq (hl B) τ⟩

/-- Only the reducible determinant case of P3 at one fixed covering scale.
The positive coefficient induction supplies the smaller LR bound. -/
@[expose] def ReducibleCoverBound : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D → ∀ d m : ℕ, 0 < m →
    ∃ E : ℕ, ∀ q : Pair, FreshReductionState q → Sincere q.source → Sincere q.target →
      PrimitiveDimension q.target → ¬ q.DetIrreducible → q.coeff = k →
      q.targetDegree = d → (∀ B, TargetLeadingLifts q B) →
      ∀ τ : AIdx (m • q.source) q.target ≃ VIdx (m • q.source) q.target,
        CoversRay τ (eulerWeightLeft q.source) → q.sourceDegree ≤ E

/-- Recover exactly the terminal bound needed in reciprocal induction. -/
theorem terminalBound_of_reducible_cover (hR : ReducibleCoverBound) {k D T : ℕ}
    (hk : 4 ≤ k) (hD : SmallerLRBound k D)
    (hmin : ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = k →
      min p.toPair.sourceDegree p.toPair.targetDegree ≤ T) :
    ∃ E, TerminalSourceDegreeBound k E := by
  classical
  have aux (d : ℕ) : ∃ E : ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative →
      p.toPair.coeff = k → p.toPair.targetDegree = d → p.toPair.sourceDegree ≤ E := by
    obtain ⟨C, m, hm, hc⟩ := degreeTransfer_or_reducible_cover (by lia) hD d
    obtain ⟨E, hE⟩ := hR k D hk hD d m hm
    refine ⟨max C E, ?_⟩
    intro p hp hpk hd
    by_contra! h
    obtain ⟨q, hq, ha, hb, ht, hi, hkq, hs, hdq, hl, τ, hcov⟩ := hc p hp hpk hd (by lia)
    have hu := hE q hq ha hb ht hi hkq hdq hl τ hcov
    lia
  choose E hE using aux
  refine ⟨max T ((Finset.range (T + 1)).sup E), ?_⟩
  intro p hp hpk
  rcases min_le_iff.mp (hmin p hp hpk) with h | h
  · exact h.trans (le_max_left _ _)
  have hm : p.toPair.targetDegree ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by lia)
  exact (hE _ p hp hpk rfl).trans ((Finset.le_sup hm).trans (le_max_right _ _))

/-- It suffices to bound the minimum only after numerical reduction, and
only in the coefficient induction above three. -/
@[expose] def ReducedMinDegreeBoundAboveThree : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D →
    ∃ C : ℕ, ∀ q : Pair, q.IsReduced → q.coeff = k → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → min q.sourceDegree q.targetDegree ≤ C

/-- All terminal source bounds from the two residual cases. At coefficients
one through three we use the unconditional results. -/
theorem terminalBound_of_reduced_min_and_reducible_cover (hM : ReducedMinDegreeBoundAboveThree)
    (hR : ReducibleCoverBound) (k D : ℕ) (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ E, TerminalSourceDegreeBound k E := by
  by_cases h : 4 ≤ k
  · obtain ⟨C, hC⟩ := hM k D h hD
    let R := numericalReductionThreshold k D
    apply terminalBound_of_reducible_cover (T := max C R) hR h hD
    intro p hp hpk
    by_contra! hn
    have hs : R < p.toPair.sourceDegree := by lia
    have ht : R < p.toPair.targetDegree := by lia
    have M : FreshReductionState p.toPair :=
      ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
    obtain ⟨q, hqk, hq, hl, h₁, h₂, ⟨N⟩⟩ := finishFreshAlgebraicReduction
      (freshAlgebraicStep_twoSidedNumerical_explicit k D hD) p.toPair M hpk hs ht
    have := hC q hq hqk hl N
    lia
  rcases show k = 3 ∨ k = 2 ∨ k = 1 by lia with rfl | rfl | rfl
  · obtain ⟨B, hB⟩ := source_bound_three
    exact ⟨_, terminalSourceDegreeBound_three_of_target_two hB⟩
  · exact ⟨0, fun p hp hpk => (no_stableNegative_coefficient_two p hp hpk).elim⟩
  refine ⟨0, ?_⟩
  intro p hp hpk
  have hn := hp.2.2.2.2
  unfold srcDeg at hn
  have hu : 2 ≤ p.toPair.coeff :=
    circ_two_le_of_stable_negative_target p.toPair.quiver.increasing (target_stable p.toPair hp)
      (by lia)
  lia

end StretchedLRFiniteness.Skeleton
