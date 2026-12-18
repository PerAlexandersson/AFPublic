/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FreshAlgebraicModelReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.TwoSidedNumericalTerminalReduction
-- Reuse the private sincere one-step implementation; no frozen source is changed.
import all AFPublic.StretchedLRFiniteness.Skeleton.TwoSidedNumericalTerminalReduction
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
import Mathlib.Tactic

/-! # Explicit low-coefficient numerical reduction thresholds -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction

/-- The arithmetic is in integers; truncation occurs only after taking the maximum. -/
@[expose] def numericalReductionThreshold (k D : ℕ) : ℕ :=
  (max (1 + ((k : ℤ) - 1) ^ 2 * ((D : ℤ) - 1)) 1).toNat

/-- Expose the explicit threshold without equating any arbitrary chosen bound to it. -/
theorem freshAlgebraicStep_twoSidedNumerical_explicit (k D : ℕ) (hD : SmallerLRBound k D) :
    FreshAlgebraicStepInput TwoSidedNumericalTerminalCertificate k
      (numericalReductionThreshold k D) := by
  let T : ℤ := 1 + ((k : ℤ) - 1) ^ 2 * ((D : ℤ) - 1)
  let R := numericalReductionThreshold k D
  intro p M hpk hs ht
  have h := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  have hlarge (a : p.quiver.Vertex → ℕ) (hneg : 1 < eulerDegree a)
      (ha : R < (eulerDegree a).toNat) : T < eulerDegree a := by
    have hnonneg : 0 ≤ eulerDegree a := by lia
    have hR : T ≤ (R : ℤ) := by
      change T ≤ ((max T 1).toNat : ℤ)
      rw [Int.toNat_of_nonneg (by lia : 0 ≤ max T 1)]
      exact le_max_left _ _
    have hh : (R : ℤ) < eulerDegree a := by
      have hh' : (R : ℤ) < ((eulerDegree a).toNat : ℤ) := by exact_mod_cast ha
      rwa [Int.toNat_of_nonneg hnonneg] at hh'
    exact hR.trans_lt hh
  have has := hlarge p.source h.2.2.2.2.1 hs
  have hat := hlarge p.target h.2.2.2.2.2 ht
  have hsmall : SmallerLRDegreeBound p.coeff D := by
    intro lam mu nu hpos hlt
    exact hD ⟨lam, mu, nu⟩ hpos (by simpa only [← hpk] using hlt)
  dsimp only [T] at has hat
  rw [← hpk] at has hat
  have hp := h.primitive_of_large_degrees p.quiver.increasing M.all_positive_lr hsmall has hat
  by_cases hb : Sincere p.target
  · have ha : Sincere p.source := by
      intro i
      have hh := h.zero_iff p.quiver.increasing i
      have hbi := hb i
      by_contra hn
      have hai : p.source i = 0 := by lia
      have hbi0 := hh.mp hai
      lia
    exact twoSided_numerical_step_of_sincere p M ha hb hp.1 hp.2 hsmall has hat
  · exact Or.inr (exists_smaller_pair_of_not_sincere p M hb)

/-- The coefficient-two reduction threshold with coefficient-one degree bound zero. -/
theorem numericalReductionThreshold_two_zero : numericalReductionThreshold 2 0 = 1 := by
  norm_num [numericalReductionThreshold]

/-- The coefficient-three threshold with smaller LR degrees at most one. -/
theorem numericalReductionThreshold_three_one : numericalReductionThreshold 3 1 = 1 := by
  norm_num [numericalReductionThreshold]

/-- Transport the reduced endpoint theorem on the actual original three-arm domain.
Only the stated lower-coefficient bound and the reduced endpoint theorem are inputs. -/
theorem coefficient_three_minDegree_of_reduced_bound
    (hsmall : SmallerLRBound 3 1)
    (hred : ∀ q : Pair, q.IsReduced → q.coeff = 3 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q → min q.sourceDegree q.targetDegree ≤ 2)
    (p : ThreeArmPair) (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 3) :
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ 2 := by
  by_contra hn
  have hs : 1 < p.toPair.sourceDegree := by lia
  have ht : 1 < p.toPair.targetDegree := by lia
  have hstep := freshAlgebraicStep_twoSidedNumerical_explicit 3 1 hsmall
  rw [numericalReductionThreshold_three_one] at hstep
  let M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  obtain ⟨q, hqk, hq, hLR, hsq, htq, ⟨N⟩⟩ :=
    finishFreshAlgebraicReduction hstep p.toPair M hk hs ht
  have h := hred q hq hqk hLR N
  lia

end StretchedLRFiniteness.Skeleton
