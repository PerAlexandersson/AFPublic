/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmStandardCertificate
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalMonotoneProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Saturation and the coefficient-one case for LR stretching

The standard-pair calculation (`prelim-the-three-arm-calculation`) applies once the
two input shapes fit in the rectangle of the output. A tableau at any positive
stretch gives these bounds, so saturation of quiver weights applies before we
know that a unit tableau exists.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace LittlewoodRichardson YoungDiagram

private theorem colLen_stretch_of_pos {n : ℕ} (hn : 0 < n) (D : YoungDiagram) :
    (D.stretch n).colLen 0 = D.colLen 0 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
    rowLen_stretch]
  exact ⟨Nat.pos_of_mul_pos_left, Nat.mul_pos hn⟩

/-- A tableau of a positive stretch gives the original rectangle bounds. -/
theorem LRTriple.fitsRectangle_of_stretch_pos (T : LRTriple) {n : ℕ} (hn : 0 < n)
    (h : 0 < lrStretch T.lam T.mu T.nu n) : T.FitsRectangle := by
  obtain ⟨S⟩ := (Nat.card_pos_iff.mp h).1
  have hw := rowLen_le_of_le S.1.le 0
  have hm := lrTableau_content_width S
  have hh := colLen_le_of_le S.1.le 0
  have hr := lrTableau_content_rank S
  simp only [rowLen_stretch, Nat.mul_le_mul_left_iff hn] at hw hm
  simp only [colLen_stretch_of_pos hn] at hh hr
  exact ⟨hw, hh, hm, hr⟩

/-- The horizontal dictionary also holds when the unit space is zero. -/
theorem LRTriple.FitsRectangle.ray {T : LRTriple} (h : T.FitsRectangle) (n : ℕ) :
    lrStretch T.lam T.mu T.nu n = circ ℂ T.standardPair.source (n • T.standardPair.target) := by
  by_cases hW : 0 < T.nu.rowLen 0
  · have he := threeArmRay_of_certificate hW (h.standardPair_shapeCertificate T) n
    have ht := congrArg (fun U : LRTriple => lrStretch U.lam U.mu U.nu n)
      (h.standardPair_shapeCertificate_toTriple T)
    exact ht.symm.trans he
  · have empty (D : YoungDiagram) (hd : D.rowLen 0 ≤ T.nu.rowLen 0) : D = ⊥ := by
      apply rowLen_injective
      funext i
      have hi := D.rowLen_anti 0 i (Nat.zero_le _)
      rw [rowLen_bot]
      lia
    have hT : T = ⟨⊥, ⊥, ⊥⟩ := by
      have hl := empty T.lam h.lamWidth
      have hm := empty T.mu h.muWidth
      have ho := empty T.nu le_rfl
      cases T
      cases hl
      cases hm
      cases ho
      rfl
    subst T
    simpa only [one_smul, biStretch_one_left] using standardPair_empty_multiplicity 1 n

/-- LR saturation for arbitrary diagrams and every positive stretch. -/
theorem lrStretch_pos_iff {lam μ ν : YoungDiagram} {n : ℕ} (hn : 0 < n) :
    0 < lrStretch lam μ ν n ↔ 0 < lrStretch lam μ ν 1 := by
  let T : LRTriple := ⟨lam, μ, ν⟩
  by_cases h : T.FitsRectangle
  · let p := T.standardPair
    have hQ := (threeArmQuiver p.width).increasing
    have hDS := Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
      Spanning.algebraicallyClosedSincereSpanningInput p.source hQ
    have hw : eulerWeightRight (n • p.target) = n • eulerWeightRight p.target := by
      funext v
      rw [eulerWeightRight_smul]
      simp only [Pi.smul_apply, nsmul_eq_mul]
    change 0 < lrStretch T.lam T.mu T.nu n ↔ 0 < lrStretch T.lam T.mu T.nu 1
    rw [h.ray, h.ray, one_smul, circ_pos_iff_semiInvariants_ne_bot hDS,
      circ_pos_iff_semiInvariants_ne_bot hDS, hw]
    exact Reduction.semiInvariants_nsmul_ne_bot_iff_general_weight hQ hDS hn
  · exact ⟨fun hp => (h (T.fitsRectangle_of_stretch_pos hn hp)).elim,
      fun hp => (h (T.fitsRectangle_of_pos hp)).elim⟩

/-- The zero and one coefficient rays are constant by saturation and generalized Fulton. -/
theorem lrStretch_eq_of_le_one {lam μ ν : YoungDiagram} (h : lrStretch lam μ ν 1 ≤ 1)
    {n : ℕ} (hn : 0 < n) : lrStretch lam μ ν n = lrStretch lam μ ν 1 := by
  by_cases hp : 0 < lrStretch lam μ ν 1
  · have hOne := le_antisymm h hp
    obtain ⟨p, hreal⟩ := initialThreeArmRay ⟨lam, μ, ν⟩ hp
    have hQ := (threeArmQuiver p.width).increasing
    have hDS := Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
      Spanning.algebraicallyClosedSincereSpanningInput p.source hQ
    have hcoeff : circ ℂ p.source p.target = 1 := by
      simpa only [one_smul] using (hreal 1 le_rfl).symm.trans hOne
    exact (hreal n hn).trans ((circ_nsmul_eq_one hQ hDS hcoeff hn).trans hOne.symm)
  · have := mt (lrStretch_pos_iff hn).mp hp
    lia

end StretchedLRFiniteness.Skeleton
