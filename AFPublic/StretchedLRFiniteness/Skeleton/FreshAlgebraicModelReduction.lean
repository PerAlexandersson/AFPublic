/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FinalModel
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR

/-! # Fresh algebraic reduction and final-only model assembly -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction

universe u v

structure FreshReductionState (p : Pair) : Prop where
  stable_negative : p.IsStableNegative
  all_positive_lr : AllPositivePairsHaveLRRealizations ℂ p.quiver.Vertex

@[expose] def FreshAlgebraicStepInput (Terminal : Pair → Type u) (k R : ℕ) : Prop :=
  ∀ p : Pair, FreshReductionState p → p.coeff = k →
    R < p.sourceDegree → R < p.targetDegree →
    (p.IsReduced ∧ Nonempty (Terminal p)) ∨ ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
      p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
      Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex

theorem finishFreshAlgebraicReduction {Terminal : Pair → Type u} {k R : ℕ}
    (hstep : FreshAlgebraicStepInput Terminal k R)
    (p : Pair) (M : FreshReductionState p) (hpk : p.coeff = k)
    (hs : R < p.sourceDegree) (ht : R < p.targetDegree) :
    ∃ q : Pair, q.coeff = k ∧ q.IsReduced ∧ HasLRSubpairRealizations q ∧
      p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
      Nonempty (Terminal q) := by
  suffices hall : ∀ n : ℕ, ∀ p : Pair, Fintype.card p.quiver.Vertex = n →
      FreshReductionState p → p.coeff = k → R < p.sourceDegree → R < p.targetDegree →
      ∃ q : Pair, q.coeff = k ∧ q.IsReduced ∧ HasLRSubpairRealizations q ∧
        p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
        Nonempty (Terminal q) from
    hall _ p rfl M hpk hs ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hcard M hpk hs ht
    rcases hstep p M hpk hs ht with ⟨hred, hterminal⟩ | ⟨q, N, hqk, hsq, htq, hsize⟩
    · exact ⟨p, hpk, hred,
        hasLRSubpairRealizations_of_allPositive p M.all_positive_lr, le_rfl, le_rfl, hterminal⟩
    · have hlt : Fintype.card q.quiver.Vertex < n := by rwa [← hcard]
      obtain ⟨r, hrk, hr, hLR, hqr, htr, hterminal⟩ := ih _ hlt q rfl N (hqk.trans hpk)
        (lt_of_lt_of_le hs hsq) (lt_of_lt_of_le ht htq)
      exact ⟨r, hrk, hr, hLR, hsq.trans hqr, htq.trans htr, hterminal⟩

@[expose] def FreshAlgebraicReductionInput (Terminal : Pair → Type u) : Prop :=
  ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D →
    ∃ R : ℕ, FreshAlgebraicStepInput Terminal k R

theorem reducedPairWithModel_of_freshAlgebraicReduction
    {Terminal : Pair → Type u} {Model : Pair → Type v}
    (hlocal : FreshAlgebraicReductionInput Terminal)
    (hfinal : ∀ q : Pair, q.IsReduced → HasLRSubpairRealizations q → Terminal q → Model q) :
    ReducedPairWithModelExists Model := by
  intro k D hk hD
  obtain ⟨R, hR⟩ := hlocal k D hk hD
  refine ⟨R, ?_⟩
  intro p hp hpk hs ht
  have M : FreshReductionState p.toPair :=
    ⟨hp, allPositivePairsHaveLRRealizations_threeArm p.width⟩
  obtain ⟨q, hqk, hq, hLR, hsq, htq, ⟨C⟩⟩ :=
    finishFreshAlgebraicReduction hR p.toPair M hpk hs ht
  exact ⟨q, hqk, hq, hLR, hsq, htq, ⟨hfinal q hq hLR C⟩⟩

end StretchedLRFiniteness.Skeleton
