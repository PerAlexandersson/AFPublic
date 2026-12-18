/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmEffectiveCertificate
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import AFPublic.StretchedLRFiniteness.Skeleton.LRConjugation
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmFiniteMultiplicity
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-! # One ordinary LR triple for every positive three-arm pair -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson YoungDiagram

/-- Certificate dilation computes both independently varying circle arguments, without
requiring nonvanishing at the dilated scale. -/
theorem threeArm_biStretch_of_shapeCertificate {W : ℕ} (hW : 0 < W)
    {a b : ThreeArm W → ℕ} (C : ThreeArmShapeCertificate a (eulerWeightRight b))
    {M : ℕ} (hM : 0 < M) (N : ℕ) :
    C.toTriple.biStretch M N = circ ℂ (M • a) (N • b) := by
  have hw : eulerWeightRight (N • b) = N • eulerWeightRight b := by
    funext v
    rw [eulerWeightRight_smul]
    simp only [Pi.smul_apply, nsmul_eq_mul]
  rw [← C.biStretch_eq hM N,
    ← threeArm_certificate_multiplicity_of_pos_width hW (C.dilate hM N)]
  rw [circ, hw]

private theorem threeArm_zeroWidth_arrowCard (u v : ThreeArm 0) :
    Fintype.card (u ⟶ v) = 0 := by
  cases u with
  | inl u => exact Fin.elim0 u.2
  | inr u =>
    have : IsEmpty (Sum.inr u ⟶ v) := ⟨fun e ↦ e.down.elim⟩
    exact Fintype.card_of_isEmpty

/-- Width zero has coefficient one for every Euler-balanced pair, including zero ranks. -/
theorem circ_threeArm_zeroWidth {a b : ThreeArm 0 → ℕ}
    (hEuler : eulerForm (ThreeArm 0) (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0) :
    circ ℂ a b = 1 := by
  have hcenter : (a (.inr ()) : ℤ) * b (.inr ()) = 0 := by
    simpa only [eulerForm, threeArm_zeroWidth_arrowCard, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.univ_eq_empty, Finset.sum_empty, Fintype.sum_unique, zero_add] using hEuler
  rw [circ, semiInvariants_eq_of_weight_eq_on_support a (eulerWeightRight b) 0 ?_]
  · exact finrank_semiInvariants_zero (threeArmQuiver 0).increasing
  · intro v hv
    cases v with
    | inl v => exact Fin.elim0 v.2
    | inr v =>
      cases v
      have ha : (a (.inr ()) : ℤ) ≠ 0 := by exact_mod_cast hv
      have hb := (mul_eq_zero.mp hcenter).resolve_left ha
      simp only [eulerWeightRight_apply, threeArm_zeroWidth_arrowCard,
        Nat.cast_zero, zero_mul, Finset.sum_const_zero, hb, neg_zero, Pi.zero_apply, add_zero]

/-- The arbitrary-positive-pair dictionary on the original inward three-arm quiver.
The existing perpendicular transport theorem carries this property to later quivers. -/
theorem allPositivePairsHaveLRRealizations_threeArm (W : ℕ) :
    AllPositivePairsHaveLRRealizations ℂ (ThreeArm W) := by
  classical
  intro a b hEuler hHom
  by_cases hW : 0 < W
  · have hc := card_VIdx_sub_card_AIdx a b
    rw [hEuler] at hc
    let τ : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
    have heff := semiInvariants_ne_bot_of_genericHom_eq_zero τ hHom
    obtain ⟨C⟩ := threeArm_exists_shapeCertificate_of_pos_width hW a (eulerWeightRight b) heff
    refine ⟨C.toTriple.lam, C.toTriple.mu, C.toTriple.nu, ?_, ?_⟩
    · intro N _
      simpa only [biStretch_one_left, one_smul] using
        threeArm_biStretch_of_shapeCertificate hW C (M := 1) (by lia) N
    · intro M hM
      rw [← biStretch_one_right lrConjugation C.toTriple M]
      simpa only [one_smul] using
        threeArm_biStretch_of_shapeCertificate hW C (M := M) (by lia) 1
  · have hW0 : W = 0 := Nat.eq_zero_of_not_pos hW
    subst W
    have hscaled (M N : ℕ) : circ ℂ (M • a) (N • b) = 1 := by
      apply circ_threeArm_zeroWidth
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [eulerForm_mul_left, eulerForm_mul_right, hEuler, mul_zero, mul_zero]
    refine ⟨⊥, ⊥, ⊥, ?_, ?_⟩
    · intro N _
      have h := hscaled 1 N
      simpa only [one_smul] using (show lrStretch ⊥ ⊥ ⊥ N = 1 by simp [lrStretch]).trans h.symm
    · intro M _
      have h := hscaled M 1
      simpa only [one_smul, transpose_bot] using
        (show lrStretch (⊥ : YoungDiagram).transpose (⊥ : YoungDiagram).transpose
          (⊥ : YoungDiagram).transpose M = 1 by simp [lrStretch]).trans h.symm

end StretchedLRFiniteness.Skeleton
