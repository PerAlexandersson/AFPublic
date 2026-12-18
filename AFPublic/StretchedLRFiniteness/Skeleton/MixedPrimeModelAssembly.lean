/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FinalModel

public import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
import Mathlib.Tactic
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain

/-! # Model-scoped finiteness from one smooth diagonal point -/

public section

namespace StretchedLRFiniteness.Skeleton

open LittlewoodRichardson

universe u

variable {Model : Pair → Type u}

/-- A relation supplied by scoped P7 contradicts the smooth point obtained from
supported mixed-prime simplicity. Retain the current smaller-coefficient bound. -/
theorem reducibleBranchAtWithModel_of_globalSpanning_and_mixedPrimeSimple
    (hDW : GlobalFactorDeterminantalSpanningInput)
    (hSimple : SupportedDiagonalMixedPrimeSimplicityInput)
    (h₃ : CoreLemma3WithModel Model)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ReducibleBranchAtWithModel Model k := by
  obtain ⟨B, hB⟩ := h₃ k D hk hD
  refine ⟨B, ?_⟩
  intro p hpk hp hLR model hsrc htgt
  by_contra hirr
  obtain ⟨T⟩ := hB p hpk hp hLR model hirr hsrc htgt
  exact T.false_of_globalSpanning_and_diagonalSmoothPoint hDW
    (supportedDiagonalSmoothPointInput_of_mixedPrimeSimple hSimple) hp hLR

/-- Qualitative P3 bounds terminal source degrees after the two model-scoped
branches exclude a reduced pair with both degrees large. -/
theorem terminalSourceDegreeBound_of_model_inputs_with_mixedPrimeSimple_bounded
    (hTr : DegreeTransferBounded) (hRed : ReducedPairWithModelExists Model)
    (hIrr : IrreducibleBranchWithModel Model)
    (hDW : GlobalFactorDeterminantalSpanningInput)
    (hSimple : SupportedDiagonalMixedPrimeSimplicityInput) (h₃ : CoreLemma3WithModel Model)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ E, TerminalSourceDegreeBound k E := by
  obtain ⟨R, hR⟩ := hRed k D hk hD
  obtain ⟨A, hA⟩ := hIrr k hk
  obtain ⟨B, hB⟩ :=
    reducibleBranchAtWithModel_of_globalSpanning_and_mixedPrimeSimple hDW hSimple h₃ hk hD
  obtain ⟨E, hE⟩ := hTr k (max R (max A B))
  refine ⟨E, fun p hp hpk ↦ hE p hp hpk ?_⟩
  by_contra hmin
  obtain ⟨q, hqk, hq, hLR, hsq, htq, ⟨model⟩⟩ :=
    hR p hp hpk (by lia) (by lia)
  have hirq := hB q hqk hq hLR model (by lia) (by lia)
  have hm := hA q hqk hq hLR model hirq
  lia

/-- Strong induction supplies the smaller-coefficient premise locally, while P4's
model provenance is retained for P5 and P7. -/
theorem exists_lrDim_bound_of_model_inputs_with_mixedPrimeSimple_bounded
    (hRec : ReciprocalReduction) (hTr : DegreeTransferBounded)
    (hRed : ReducedPairWithModelExists Model) (hIrr : IrreducibleBranchWithModel Model)
    (hDW : GlobalFactorDeterminantalSpanningInput)
    (hSimple : SupportedDiagonalMixedPrimeSimplicityInput) (h₃ : CoreLemma3WithModel Model) :
    ∀ k, 1 ≤ k → ∃ D, ∀ T : LRTriple,
      lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ D := by
  exact exists_lrDim_bound_of_terminal_bounds hRec
    (fun _ _ hk hD ↦ terminalSourceDegreeBound_of_model_inputs_with_mixedPrimeSimple_bounded
      hTr hRed hIrr hDW hSimple h₃ hk hD)

end StretchedLRFiniteness.Skeleton
