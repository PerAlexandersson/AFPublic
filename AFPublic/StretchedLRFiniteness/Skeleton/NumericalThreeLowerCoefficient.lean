/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeConnectingCertificate
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalMonotoneProof
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalTree
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedAssembly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The explicit smaller-coefficient base of the affine pilot -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson Filter

/-- The already proved generalized Fulton theorem supplies the exact degree-zero base. -/
theorem smallerLRBound_two_zero_affine : SmallerLRBound 2 0 := by
  intro T hpos hlt
  have hOne : lrStretch T.lam T.mu T.nu 1 = 1 := by lia
  obtain ⟨p, hreal⟩ := initialThreeArmRay T hpos
  have hcoeff : circ ℂ p.source p.target = 1 := by
    simpa only [one_smul] using (hreal 1 le_rfl).symm.trans hOne
  have hQ := (threeArmQuiver p.width).increasing
  have hDS :=
    Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
    Spanning.algebraicallyClosedSincereSpanningInput p.source hQ
  apply Nat.le_of_eq
  apply lrDim_eq_zero_of_stretch_eq_one
  intro n hn
  exact (hreal n hn).trans (circ_nsmul_eq_one hQ hDS hcoeff (by lia))

/-- The actual reducer increases both degrees and retains the two numerical certificates. -/
theorem no_stableNegative_coefficient_two_of_no_reduced
    (hno : ∀ q : Pair, q.IsReduced → q.coeff = 2 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → False)
    (p : ThreeArmPair) (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 2) : False := by
  have hs : 1 < p.toPair.sourceDegree := Int.lt_toNat.mpr hp.2.2.2.1
  have ht : 1 < p.toPair.targetDegree := Int.lt_toNat.mpr hp.2.2.2.2
  have hstep := freshAlgebraicStep_twoSidedNumerical_explicit 2 0 smallerLRBound_two_zero_affine
  rw [numericalReductionThreshold_two_zero] at hstep
  let M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  obtain ⟨q, hqk, hq, hLR, _, _, ⟨N⟩⟩ :=
    finishFreshAlgebraicReduction hstep p.toPair M hk hs ht
  exact hno q hq hqk hLR N

/-- Coefficient-two terminal absence gives ordinary degree at most one by the exact
`(k - 1) * max 1 (max D B)` formula; no arbitrary existential P2 bound is identified. -/
theorem smallerLRBound_three_one_of_no_reduced_two
    (hno : ∀ q : Pair, q.IsReduced → q.coeff = 2 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → False) : SmallerLRBound 3 1 := by
  have hterminal : TerminalSourceDegreeBound 2 0 := by
    intro p hp hk
    exact (no_stableNegative_coefficient_two_of_no_reduced hno p hp hk).elim
  intro T hpos hlt
  by_cases hOne : lrStretch T.lam T.mu T.nu 1 = 1
  · have hsmall := smallerLRBound_two_zero_affine T hpos (by lia)
    lia
  have hTwo : lrStretch T.lam T.mu T.nu 1 = 2 := by lia
  obtain ⟨p, hreal⟩ := initialThreeArmRay T hpos
  have hcoeff : p.toPair.coeff = 2 := by
    change circ ℂ p.source p.target = 2
    simpa only [one_smul] using (hreal 1 le_rfl).symm.trans hTwo
  have hg := threeArm_rayGrowthUpperBound_of_terminal_bounds
    Spanning.algebraicallyClosedSincereSpanningInput terminalThreeArmRay
    smallerLRBound_two_zero_affine hterminal p (by rw [hcoeff]; decide) (by rw [hcoeff])
  apply lrDim_le_of_rayGrowthUpperBound hpos
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  rw [hreal n hn1]
  simpa only [hcoeff, Nat.reduceSub, max_self, max_eq_left (by decide : 0 ≤ 1), one_mul]
    using hn

/-- The complete proved implication on the original domain. The two remaining
inputs are precisely reduced coefficient-two exclusion and the actual coefficient-three
connecting certificates, not a presumed smaller-degree numerical bound. -/
theorem coefficient_three_minDegree_of_affine_endpoint_certificates
    (hnoTwo : ∀ q : Pair, q.IsReduced → q.coeff = 2 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → False)
    (hcertThree : ∀ q : Pair, q.IsReduced → q.coeff = 3 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q →
        Nonempty (AffineConnectingCertificate q.sourceDegree q.coeff) ∨
          Nonempty (AffineConnectingCertificate q.targetDegree q.coeff))
    (p : ThreeArmPair) (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 3) :
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ 2 :=
  coefficient_three_minDegree_of_connecting_certificates
    (smallerLRBound_three_one_of_no_reduced_two hnoTwo) hcertThree p hp hk

end StretchedLRFiniteness.Skeleton
