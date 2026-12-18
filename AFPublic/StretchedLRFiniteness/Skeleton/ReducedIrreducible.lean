/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SplitCut
import AFPublic.StretchedLRFiniteness.Skeleton.PaddingSurvival

/-!
# Irreducibility of the determinant for reduced pairs

The split cut from `core-lemma-3` has a positive outgoing Ext arrow.
Completing the corresponding tests to full sources rules out splitting.
-/

namespace StretchedLRFiniteness.Skeleton

/-- A reduced pair with LR subpair realizations has irreducible
joint determinant, independently of its coefficient. -/
public theorem detIrreducible_of_reduced {p : Pair} (hp : p.IsReduced)
    (hLR : HasLRSubpairRealizations p) : p.DetIrreducible := by
  by_contra hred
  obtain ⟨D, S, _, _, _, ⟨i, hi, j, hj, he⟩, hsplit⟩ :=
    exists_splitCut_of_reducible hp hLR hred
  exact D.not_splitsOnCharts_of_extArrow hp he (hsplit i hi j hj he)

open Quiver.RepSpace

/-- The outstanding numerical estimate in the coefficient induction.
The rank component may be taken in either orientation. -/
@[expose] public def EndExtensionBound : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D →
    ∃ E : ℕ, ∀ p : Pair, p.IsReduced → p.coeff = k → HasLRSubpairRealizations p →
      TwoSidedNumericalTerminalCertificate p → p.DetIrreducible →
      ∀ q : Pair, q = p ∨ q = reciprocalPair p → ∀ a b c, InteriorRank q a b c →
        min (genericExt q.source a ℂ) (genericExt c q.target ℂ) ≤ E

/-- The reducible alternative is impossible at every coefficient. -/
public theorem endExtensionBound_iff : EndExtensionBound ↔ ReducedMinDegreeBoundAboveThree := by
  rw [← interiorExtensionBound_iff]
  constructor
  · intro h k D hk hD
    obtain ⟨E, hE⟩ := h k D hk hD
    refine ⟨E, fun p hp hpk hLR ht ↦ ⟨?_, hE p hp hpk hLR ht⟩⟩
    exact fun hr ↦ (hr (detIrreducible_of_reduced hp hLR)).elim
  · intro h k D hk hD
    obtain ⟨E, hE⟩ := h k D hk hD
    exact ⟨E, fun p hp hpk hLR ht ↦ (hE p hp hpk hLR ht).2⟩

end StretchedLRFiniteness.Skeleton
