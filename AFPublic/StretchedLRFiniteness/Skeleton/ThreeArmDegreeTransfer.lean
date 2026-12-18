/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmLifts
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmEffectiveCertificate
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmFiniteMultiplicity
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.StretchedLRFiniteness.Skeleton.LRConjugation
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import all AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalMonotoneProof
import all AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.CircleBaseChange
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import Mathlib.Tactic

/-! # Degree transfer for irreducible three-arm pairs -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson

variable (p : ThreeArmPair)

private theorem target_finrank (hp : p.toPair.IsStableNegative) (m n : ℕ) :
    Module.finrank ℂ (semiInvariants ℂ (m • p.target) (n • eulerWeightLeft p.source)) =
      circ ℂ (n • p.source) (m • p.target) := by
  classical
  have he : eulerForm (ThreeArm p.width) (fun i => (p.source i : ℤ))
      (fun i => ((m • p.target) i : ℤ)) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [eulerForm_mul_right, show eulerForm (ThreeArm p.width) (fun i => (p.source i : ℤ))
      (fun i => (p.target i : ℤ)) = 0 from hp.1.1, mul_zero]
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul he n
  have hw : coordLeftEulerWeight (n • p.source) = n • eulerWeightLeft p.source := by
    rw [coordLeftEulerWeight_nsmul]
    rfl
  rw [← hw]
  rw [← eulerWeightLeft_eq_coordLeftEulerWeight]
  exact target_finrank_eq_circ (Q := threeArmQuiver p.width) τ

private theorem target_bistretch (hp : p.toPair.IsStableNegative) (hw : 0 < p.width)
    (C : ThreeArmShapeCertificate p.target (eulerWeightLeft p.source))
    (m n : ℕ) (hm : 0 < m) :
    C.toTriple.biStretch m n = circ ℂ (n • p.source) (m • p.target) := by
  rw [← C.biStretch_eq hm n, ← threeArm_certificate_multiplicity_of_pos_width hw,
    target_finrank p hp m n]

/-- Stable negative three-arm pairs of positive coefficient have all reciprocal lifts. -/
theorem targetLeadingLifts_threeArm (hp : p.toPair.IsStableNegative) (hk : 0 < p.toPair.coeff)
    (B : ℕ) : TargetLeadingLifts p.toPair B := by
  have hd := hp.2.2.2.1
  change 1 < 1 - eulerForm (ThreeArm p.width) (fun v => (p.source v : ℤ))
    (fun v => (p.source v : ℤ)) at hd
  have hw : 0 < p.width := width_pos_of_selfEuler_neg p.source (by lia)
  have he : semiInvariants ℂ p.target (eulerWeightLeft p.source) ≠ ⊥ := by
    intro he
    have H := target_finrank p hp 1 1
    rw [one_smul, one_smul, he, finrank_bot, one_smul] at H
    exact hk.ne H
  obtain ⟨C⟩ := threeArm_exists_shapeCertificate_of_pos_width hw _ _ he
  let T : LRTriple := ⟨C.toTriple.lam.transpose, C.toTriple.mu.transpose, C.toTriple.nu.transpose⟩
  have ht : LRRealization p.toPair T := by
    constructor
    · intro n hn
      have H := target_bistretch p hp hw C n 1 hn
      rw [biStretch_one_right lrConjugation, one_smul] at H
      exact H
    intro n hn
    simp only [T, YoungDiagram.transpose_transpose]
    have H := target_bistretch p hp hw C 1 n Nat.one_pos
    rw [biStretch_one_left, one_smul] at H
    exact H
  refine ⟨T, ht, p.target (.inr ()), ?_⟩
  simp only [T, YoungDiagram.transpose_transpose]
  have hb (h : Fin 3) : (C.shape h p.width).colLen 0 ≤ p.target (.inr ()) := by
    rw [← armRank_center p.target h]
    exact (C.arm h).incoming_bound le_rfl
  exact ⟨hb 0, hb 1, C.complement.right_bound, C.leadingLifts hw B⟩

/-- Uniform P3 for sincere stable negative three-arm pairs with primitive
target and irreducible determinant. -/
theorem degreeTransfer_primitive_irreducible {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ E : ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative → Sincere p.source →
      Sincere p.target → PrimitiveDimension p.target → p.toPair.DetIrreducible →
      p.toPair.coeff = k → min p.toPair.sourceDegree p.toPair.targetDegree ≤ d →
        p.toPair.sourceDegree ≤ E := by
  obtain ⟨B, C, hC⟩ := source_bound_of_leading_lifts hk d
  refine ⟨max d C, ?_⟩
  intro p hp ha hb ht hi hpk hmin
  rcases min_le_iff.mp hmin with h | h
  · exact h.trans (le_max_left _ _)
  have hl := hasLRSubpairRealizations_of_allPositive p.toPair
    (allPositivePairsHaveLRRealizations_threeArm p.width)
  exact (hC p.toPair hp ha hb ht hpk hl hi h
    (targetLeadingLifts_threeArm p hp (by lia) B)).trans (le_max_right _ _)

/-- Uniform P3 on the reduced irreducible three-arm branch, with no
extra covering hypothesis and no restriction on the degree bound. -/
theorem degreeTransfer_reduced_irreducible {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ E : ℕ, ∀ p : ThreeArmPair, p.toPair.IsReduced → p.toPair.DetIrreducible →
      p.toPair.coeff = k → min p.toPair.sourceDegree p.toPair.targetDegree ≤ d →
        p.toPair.sourceDegree ≤ E := by
  obtain ⟨E, h⟩ := degreeTransfer_primitive_irreducible hk d
  exact ⟨E, fun p hp => h p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1⟩

end StretchedLRFiniteness.Skeleton
