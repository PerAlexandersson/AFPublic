/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalTree
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# LR degrees in the two stretching directions

The degree identification for stable pairs and the bound at smaller coefficients
apply to both LR realizations in the induction of `reciprocal-theorem-1`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson

/-- The two LR dimensions of a stable negative pair are its source and target degrees. -/
theorem lrDegrees_of_stable_negative {p : Pair} (hp : p.IsStableNegative)
    {T : LRTriple} (hr : LRRealization p T) :
    lrDim T.lam T.mu T.nu = p.sourceDegree ∧
      lrDim T.lam.transpose T.mu.transpose T.nu.transpose = p.targetDegree := by
  classical
  have h := (pair_isStableNegative_iff_shared p).mp hp
  obtain ⟨A, hA⟩ := h.2.2.1.exists_point
  obtain ⟨B, hB⟩ := h.2.2.2.1.exists_point
  have hw : coordLeftEulerWeight p.source = leftEulerWeight p.source :=
    funext fun i ↦ coordLeftEulerWeight_eq_eulerForm p.source i
  rw [hw] at hB
  have hSpan := Spanning.algebraicallyClosedSincereSpanningInput
  have hs := source_lrDim_eq_eulerDegree_of_stable (T := T) hSpan p.quiver.increasing
    ⟨_, hA⟩ hr.1
  have hrec : ReciprocalLRRealization p.source p.target T.lam T.mu T.nu := hr.2
  have ht := stable_reciprocal_lrDim_eq_eulerDegree_of_algebraicallyClosedSincere
    hSpan p.quiver.increasing ⟨_, hB⟩ hrec
  constructor
  · simpa only [Int.toNat_natCast, Pair.sourceDegree, srcDeg] using congrArg Int.toNat hs
  · simpa only [Int.toNat_natCast, Pair.targetDegree, srcDeg] using congrArg Int.toNat ht

/-- Both LR realizations at level one have the pair's coefficient, so the
smaller-coefficient hypothesis bounds both LR degrees. -/
theorem lrDegrees_le_of_smaller {p : Pair} {k D : ℕ} (hD : SmallerLRBound k D)
    (hp : 0 < p.coeff) (hk : p.coeff < k) {T : LRTriple} (hr : LRRealization p T) :
    lrDim T.lam T.mu T.nu ≤ D ∧
      lrDim T.lam.transpose T.mu.transpose T.nu.transpose ≤ D := by
  have hs : lrStretch T.lam T.mu T.nu 1 = p.coeff := by
    rw [hr.1 1 le_rfl, one_smul]
    rfl
  let U : LRTriple := ⟨T.lam.transpose, T.mu.transpose, T.nu.transpose⟩
  have ht : lrStretch U.lam U.mu U.nu 1 = p.coeff := by
    change lrStretch T.lam.transpose T.mu.transpose T.nu.transpose 1 = p.coeff
    rw [hr.2 1 le_rfl, one_smul]
    rfl
  exact ⟨hD T (hs ▸ hp) (hs ▸ hk), hD U (ht ▸ hp) (ht ▸ hk)⟩

end StretchedLRFiniteness.Skeleton
