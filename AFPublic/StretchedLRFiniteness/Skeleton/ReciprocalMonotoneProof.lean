/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmFiniteMultiplicity
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMonotoneCertificate
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmStableDimensions
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmStandardCertificate
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalTree

/-! # The reciprocal three-arm Cauchy input from the monotone calculation -/

public section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace LittlewoodRichardson

/-- The proved finite multiplicity calculation and certificate dilation give the whole
ordinary horizontal ray on nonempty arms, including the zero dilation. -/
theorem threeArmRay_of_certificate {W : ℕ} (hW : 0 < W)
    {a b : ThreeArm W → ℕ} (C : ThreeArmShapeCertificate a (eulerWeightRight b)) :
    ∀ n : ℕ, lrStretch C.toTriple.lam C.toTriple.mu C.toTriple.nu n =
      circ ℂ a (n • b) := by
  intro n
  have hw : eulerWeightRight (n • b) = n • eulerWeightRight b := by
    funext v
    rw [eulerWeightRight_smul]
    simp only [Pi.smul_apply, nsmul_eq_mul]
  calc
    _ = C.toTriple.biStretch 1 n := (biStretch_one_left C.toTriple n).symm
    _ = Nat.card (TauCeti.LRTableau (C.dilate (M := 1) (by lia) n).toTriple.lam
        (C.dilate (M := 1) (by lia) n).toTriple.nu
        (C.dilate (M := 1) (by lia) n).toTriple.mu) :=
      (C.biStretch_eq (M := 1) (by lia) n).symm
    _ = Module.finrank ℂ (semiInvariants ℂ (1 • a) (n • eulerWeightRight b)) :=
      (threeArm_certificate_multiplicity_of_pos_width hW (C.dilate (M := 1) (by lia) n)).symm
    _ = circ ℂ a (n • b) := by rw [one_smul, circ, hw]

/-- The standard explicit certificate retains the original LR triple on the initial ray. -/
theorem initialThreeArmRay : InitialThreeArmRay := by
  intro T hT
  refine ⟨T.standardPair, fun n _ ↦ ?_⟩
  by_cases hW : 0 < T.nu.rowLen 0
  · have he := threeArmRay_of_certificate hW (standardPair_shapeCertificate T hT) n
    have ht := congrArg (fun S : LRTriple ↦ lrStretch S.lam S.mu S.nu n)
      (standardPair_shapeCertificate_toTriple T hT)
    exact ht.symm.trans he
  · have hW0 : T.nu.rowLen 0 = 0 := Nat.eq_zero_of_not_pos hW
    obtain ⟨hl, hm, hn⟩ := lrTriple_empty_of_width_zero T hT hW0
    have he : T = ⟨⊥, ⊥, ⊥⟩ := by cases T; cases hl; cases hm; cases hn; rfl
    subst T
    simpa only [one_smul, biStretch_one_left] using standardPair_empty_multiplicity 1 n

private theorem width_pos_of_selfEuler_neg {W : ℕ} (a : ThreeArm W → ℕ)
    (ha : eulerForm (ThreeArm W) (fun v ↦ (a v : ℤ)) (fun v ↦ (a v : ℤ)) < 0) :
    0 < W := by
  by_contra hn
  have hW : W = 0 := Nat.eq_zero_of_not_pos hn
  subst W
  have hc (u v : ThreeArm 0) : Fintype.card (u ⟶ v) = 0 := by
    cases u with
    | inl u => exact Fin.elim0 u.2
    | inr u =>
      have : IsEmpty (Sum.inr u ⟶ v) := ⟨fun e ↦ e.down.elim⟩
      exact Fintype.card_of_isEmpty
  simp only [eulerForm, hc, Nat.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero,
    Fintype.sum_sum_type, Fintype.sum_prod_type] at ha
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero,
    Fintype.sum_unique, zero_add] at ha
  nlinarith [sq_nonneg (a (.inr ()) : ℤ)]

/-- The terminal stable-negative pairs supply monotone dimensions and the explicit
nonnegative-column certificate, without a general certificate-existence premise. -/
theorem terminalThreeArmRay : TerminalThreeArmRay := by
  intro p hp
  have hm := threeArmArmMonotone_of_isStableNegative p hp
  have hd := hp.2.2.2.1
  change 1 < 1 - eulerForm (ThreeArm p.width) (fun v ↦ (p.source v : ℤ))
    (fun v ↦ (p.source v : ℤ)) at hd
  have hW : 0 < p.width := width_pos_of_selfEuler_neg p.source (by lia)
  let C := monotoneThreeArmCertificate p.source p.target hm.1 hm.2
  exact ⟨C.toTriple, fun n _ ↦ threeArmRay_of_certificate hW C n⟩

/-- The reciprocal reduction, with its finite Cauchy and DW spanning steps discharged. -/
theorem reciprocalReduction : ReciprocalReduction :=
  reciprocalReduction_of_horizontalDictionaries
    Quiver.RepSpace.Spanning.algebraicallyClosedSincereSpanningInput
    initialThreeArmRay terminalThreeArmRay

end StretchedLRFiniteness.Skeleton
