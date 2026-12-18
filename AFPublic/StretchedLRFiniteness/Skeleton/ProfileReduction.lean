/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ProfileBoundary
public import AFPublic.StretchedLRFiniteness.Skeleton.GcdOnePoles
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeReduction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveDegreeStopping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalNoBoundaryCertificates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Eliminating fixed divisors on both sides

In `reduction-the-reduced-pair-used-in-the-final-argument` we assume
only the source degree is large. It forces the target to be primitive
by coefficient descent and the source by the scaled degree bound.
We allow both degrees to increase and retain all profile covers.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

private theorem primitive_of_large_target (p : Pair) (M : FreshReductionState p)
    {D : ℕ} (hD : SmallerLRBound p.coeff D)
    (ht : numericalReductionThreshold p.coeff D < p.targetDegree) :
    PrimitiveDimension p.target := by
  classical
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  obtain ⟨x, hx⟩ := hs.2.2.2.1.exists_point
  have hw : coordLeftEulerWeight p.source = leftEulerWeight p.source :=
    funext fun i => coordLeftEulerWeight_eq_eulerForm p.source i
  rw [hw] at hx
  have hneg := hs.2.2.2.2.2
  have hsmall : SmallerLRDegreeBound p.coeff D :=
    fun lam μ ν h₁ h₂ => hD ⟨lam, μ, ν⟩ h₁ h₂
  apply primitiveDimension_of_large_degree p.quiver.increasing p.source p.target
    ⟨_, hx⟩ _ M.all_positive_lr hsmall
  · change 1 + ((p.coeff : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree p.target
    change numericalReductionThreshold p.coeff D < (eulerDegree p.target).toNat at ht
    unfold numericalReductionThreshold at ht
    lia
  · unfold eulerDegree at hneg
    lia

private def SmallerStep (p : Pair) : Prop :=
  ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
    p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
    Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex ∧ PreservesProfiles p q

private theorem gcd_or_step (p : Pair) (M : FreshReductionState p)
    (ha : Sincere p.source) (hb : Sincere p.target) (hp : PrimitiveDimension p.target) :
    characterGcdOne p.target (eulerWeightLeft p.source) ∨ SmallerStep p := by
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  obtain ⟨x, hx⟩ := hs.2.2.2.1.exists_point
  obtain ⟨C⟩ := exists_numericalEulerCharacter p.quiver.increasing p.source p.target ha hp
    ⟨_, hx⟩
  by_cases hboundary : HasDivisorialComplement
      {B : CoordRep ℂ p.quiver.Vertex p.target | IsSemistable C.character B}
  · obtain ⟨f, hf, hmiss⟩ := hboundary
    obtain ⟨q, hq, hk, hu, hv, hcard, hcov⟩ :=
      exists_smaller_pair_with_profiles p M hb hp C f hf hmiss
    exact .inr ⟨q, hq, hk, hu, hv.ge, hcard, hcov⟩
  left
  rw [eulerWeightLeft_eq_coordLeftEulerWeight]
  exact C.gcdOne_of_no_boundary p.quiver.increasing hs hboundary

private theorem SmallerStep.reverse {p : Pair} (h : SmallerStep (reciprocalPair p)) :
    SmallerStep p := by
  obtain ⟨q, hq, hc, hs, ht, hcard, hcov⟩ := h
  refine ⟨reciprocalPair q, hq.reciprocal, ?_, ?_, ?_, ?_,
    ((preservesProfiles_reciprocal p).trans hcov).trans (preservesProfiles_reciprocal q)⟩
  · rw [reciprocalPair_coeff, hc, reciprocalPair_coeff]
  · simpa only [reciprocalPair_sourceDegree, reciprocalPair_targetDegree] using ht
  · simpa only [reciprocalPair_sourceDegree, reciprocalPair_targetDegree] using hs
  · simpa only [reciprocalPair_card] using hcard

private theorem unitGcdOne_of_reciprocal (p : Pair)
    (hg : characterGcdOne (reciprocalPair p).target
      (eulerWeightLeft (reciprocalPair p).source)) : unitGcdOne p.source p.target := by
  rw [eulerWeightLeft_eq_coordLeftEulerWeight] at hg
  have heq : coordLeftEulerWeight (fun i : p.quiver.Vertexᵒᵖ => p.target i.unop) =
      fun i : p.quiver.Vertexᵒᵖ => -eulerWeightRight p.target i.unop :=
    funext fun i => coordLeftEulerWeight_op p.target i.unop
  change characterGcdOne (fun i : p.quiver.Vertexᵒᵖ => p.source i.unop)
    (coordLeftEulerWeight (fun i : p.quiver.Vertexᵒᵖ => p.target i.unop)) at hg
  rw [heq] at hg
  exact (characterGcdOne_opposite_iff (k := ℂ) p.source (eulerWeightRight p.target)).mp hg

private theorem delete_step (p : Pair) (M : FreshReductionState p)
    (ht : ¬ Sincere p.target) : SmallerStep p := by
  classical
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  obtain ⟨v, hv⟩ := not_forall.mp ht
  have hb : p.target v = 0 := by lia
  have ha := (hs.zero_iff p.quiver.increasing v).mpr hb
  let q := deletePair p v
  have hq : FreshReductionState q :=
    ⟨(pair_isStableNegative_iff_shared q).mpr (hs.deleteVertex v ha hb),
      allPositivePairsHaveLRRealizations_deleteVertex M.all_positive_lr v⟩
  have hu : q.sourceDegree = p.sourceDegree :=
    congrArg Int.toNat (eulerDegree_deleteVertex p.source v ha)
  have hw : q.targetDegree = p.targetDegree :=
    congrArg Int.toNat (eulerDegree_deleteVertex p.target v hb)
  refine ⟨q, hq, circ_deleteVertex v ha hb, hu.ge, hw.ge, ?_, preservesProfiles_delete p v⟩
  change Fintype.card (DeletedVertex v) < Fintype.card p.quiver.Vertex
  have := deleteVertex_card v
  lia

/-- A large source admits reduction all the way to gcd one on both
sides. The covering level can be chosen after seeing the final degrees. -/
theorem exists_bilateral_gcdOne_with_profiles {D : ℕ} (p : Pair) (M : FreshReductionState p)
    (hD : SmallerLRBound p.coeff D) (hl : max D (numericalReductionThreshold p.coeff D) <
      p.sourceDegree) :
    ∃ q : Pair, FreshReductionState q ∧ Sincere q.source ∧ Sincere q.target ∧
      unitGcdOne q.source q.target ∧ characterGcdOne q.target (eulerWeightLeft q.source) ∧
      q.coeff = p.coeff ∧ p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
      PreservesProfiles p q := by
  classical
  generalize hn : Fintype.card p.quiver.Vertex = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
  by_cases h : SmallerStep p
  · obtain ⟨q, hq, hk, hs, ht, hcard, hc⟩ := h
    obtain ⟨r, hr, ha, hb, hu, hv, hrk, hrs, hrt, hrc⟩ :=
      ih _ (hcard.trans_eq hn) q hq (by rwa [hk]) (by rw [hk]; exact hl.trans_le hs) rfl
    exact ⟨r, hr, ha, hb, hu, hv, hrk.trans hk, hs.trans hrs, ht.trans hrt, hc.trans hrc⟩
  have hb : Sincere p.target := by_contra fun ht => h (delete_step p M ht)
  have hs := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  have ha : Sincere p.source := fun i =>
    Nat.pos_of_ne_zero fun he => (hb i).ne' ((hs.zero_iff p.quiver.increasing i).mp he)
  have hp : PrimitiveDimension p.target := by
    by_contra hh
    have := sourceDegree_le_of_nonprimitive_target p M.stable_negative
      (hasLRSubpairRealizations_of_allPositive p M.all_positive_lr) hD hh
    lia
  have hpr := primitive_of_large_target (reciprocalPair p) M.reciprocal
    (D := D) (by rwa [reciprocalPair_coeff])
    (by rw [reciprocalPair_coeff, reciprocalPair_targetDegree]; lia)
  have hg := (gcd_or_step p M ha hb hp).resolve_right h
  have hu := (gcd_or_step (reciprocalPair p) M.reciprocal (fun i => hb i.unop)
    (fun i => ha i.unop) hpr).resolve_right (fun hs => h hs.reverse)
  exact ⟨p, M, ha, hb, unitGcdOne_of_reciprocal p hu, hg, rfl, le_rfl, le_rfl,
    fun _ _ h => h⟩

end StretchedLRFiniteness.Skeleton
