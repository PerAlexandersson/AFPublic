/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import AFPublic.StretchedLRFiniteness.Skeleton.LeastFailure

/-!
# Reciprocal reduction and terminal source-degree bounds

`ReciprocalReduction` is the numerical P2 input: bounds at smaller positive
coefficients and on coefficient-`k` terminal source degrees bound ordinary LR degrees.
`exists_lrDim_bound_of_terminal_bounds` performs the strong induction on `k`.
The geometric branches enter only through the terminal-bound premise.

Sources: companion `reciprocal-theorem-1`,
`reciprocal-consequences-for-the-general-conjecture`, and
`core-completion-of-the-argument`. The proved three-arm construction of P2 is in
`ReciprocalMonotoneProof`. Here we make the transfer and branch
hypotheses explicit.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace LittlewoodRichardson

/-- Source-side data sufficient for the least-failure argument. We require no
two-variable formula, second binomial parameter, or reciprocal degree identity.
Companion `reciprocal-theorem-1`. -/
structure ReciprocalDegreeData (T : LRTriple) (k : ℕ) where
  binomialCount : ℕ
  a : Fin binomialCount → ℕ
  a_le : ∀ i, a i ≤ k - 1
  binomialCount_le : binomialCount ≤ k - 1
  pairCount : ℕ
  terminal : Fin pairCount → ThreeArmPair
  stable : ∀ i, (terminal i).toPair.IsStableNegative
  coefficient_ge_three : ∀ i, 3 ≤ (terminal i).toPair.coeff
  coefficient_dvd : ∀ i, (terminal i).toPair.coeff ∣ k
  pairCount_le : pairCount ≤ Nat.log 3 k
  realization : ∀ i, ∃ U : LRTriple, LRRealization (terminal i).toPair U ∧
    lrDim U.lam U.mu U.nu = (terminal i).toPair.sourceDegree
  source_degree : lrDim T.lam T.mu T.nu =
    (∑ i, a i) + ∑ j, (terminal j).toPair.sourceDegree

/-- Weaker P2: existence of source-degree data at each positive LR coefficient. -/
def ReciprocalDegreeFactorization : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    Nonempty (ReciprocalDegreeData T (lrStretch T.lam T.mu T.nu 1))

/-- A source-degree bound for terminal stable negative three-arm pairs. -/
def TerminalSourceDegreeBound (k B : ℕ) : Prop :=
  ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = k →
    p.toPair.sourceDegree ≤ B

/-- The ordinary-LR analogue of `PairData.ReciprocalReduction`: bounds at smaller
positive coefficients and on coefficient-`k` terminal pairs bound all coefficient-`k`
LR degrees. This is the only P2 consequence consumed by the induction below. -/
def ReciprocalReduction : Prop :=
  ∀ k D B : ℕ, 1 ≤ k → SmallerLRBound k D → TerminalSourceDegreeBound k B →
    ∃ E, ∀ T : LRTriple, lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ E

/-- Concrete P3 turns a bound for the smaller terminal degree into a source bound.
The finite maximum avoids assuming that the transfer constant is monotone. -/
theorem DegreeTransfer.exists_terminal_source_bound (h : DegreeTransfer) (k T : ℕ) :
    ∃ E, ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = k →
      min p.toPair.sourceDegree p.toPair.targetDegree ≤ T → p.toPair.sourceDegree ≤ E := by
  classical
  obtain ⟨C, hC⟩ := h
  let M := (Finset.range (T + 1)).sup C
  refine ⟨max T (M * (k - 1) ^ 2), ?_⟩
  intro p hp hpk hmin
  rcases min_le_iff.mp hmin with hs | ht
  · exact hs.trans (le_max_left _ _)
  · have hCM : C p.toPair.targetDegree ≤ M :=
      Finset.le_sup (Finset.mem_range.mpr (by lia))
    have hb := hC p hp
    rw [hpk] at hb
    exact (hb.trans (Nat.mul_le_mul_right _ hCM)).trans (le_max_right _ _)

/-- The concrete branch inputs bound terminal degrees at a least failing coefficient.
The output of P4 carries the LR-subpair admissibility required by P5 and completion. -/
theorem terminalSourceDegreeBound_of_smallerLR
    (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (hCore : ReducibleBranch)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ E, TerminalSourceDegreeBound k E := by
  obtain ⟨R, hR⟩ := hRed k D hk hD
  obtain ⟨A, hA⟩ := hIrr k hk
  obtain ⟨B, hB⟩ := hCore k hk
  obtain ⟨E, hE⟩ := hTr.exists_terminal_source_bound k (max R (max A B))
  refine ⟨E, fun p hp hpk ↦ hE p hp hpk ?_⟩
  by_contra hmin
  obtain ⟨q, hqk, hq, hLR, hsq, htq⟩ := hR p hp hpk (by lia) (by lia)
  have hirq := hB q hqk hq hLR (by lia) (by lia)
  have hm := hA q hqk hq hLR hirq
  lia

/-- Positive coefficients below a fixed coefficient have a common LR degree bound. -/
theorem exists_smallerLRBound {k : ℕ}
    (h : ∀ j, j < k → 1 ≤ j →
      ∃ D, ∀ T : LRTriple, lrStretch T.lam T.mu T.nu 1 = j → lrDim T.lam T.mu T.nu ≤ D) :
    ∃ D, SmallerLRBound k D := by
  classical
  let b : Fin k → ℕ := fun j ↦
    if hj : 1 ≤ j.val then Classical.choose (h j.val j.isLt hj) else 0
  refine ⟨Finset.univ.sup b, ?_⟩
  intro T hpos hlt
  let j := lrStretch T.lam T.mu T.nu 1
  have hj : 1 ≤ j := by lia
  have hbound : ∀ U : LRTriple, lrStretch U.lam U.mu U.nu 1 = j →
      lrDim U.lam U.mu U.nu ≤ b ⟨j, hlt⟩ := by
    dsimp [b]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (h j hlt hj)
  exact (hbound T rfl).trans (Finset.le_sup (Finset.mem_univ (⟨j, hlt⟩ : Fin k)))

/-- A terminal source bound at each least failing coefficient gives the LR degree bound.
The geometric branches supply only the terminal-bound premise. -/
theorem exists_lrDim_bound_of_terminal_bounds
    (hRec : ReciprocalReduction)
    (hTerminal : ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D →
      ∃ B, TerminalSourceDegreeBound k B) :
    ∀ k, 1 ≤ k → ∃ D, ∀ T : LRTriple,
      lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ D := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨D, hD⟩ := exists_smallerLRBound ih
    obtain ⟨B, hB⟩ := hTerminal k D hk hD
    exact hRec k D B hk hD hB

/-- Concrete least-failure induction with numerical reciprocal reduction as P2.
The other four propositions remain explicit geometric inputs. No P1 dictionary is
needed: the weaker P2 input already starts with an ordinary LR triple. -/
theorem exists_lrDim_bound_of_reciprocalReduction_inputs
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (hCore : ReducibleBranch) :
    ∀ k, 1 ≤ k → ∃ D, ∀ T : LRTriple,
      lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ D := by
  exact exists_lrDim_bound_of_terminal_bounds hRec
    (fun _ _ hk hD ↦ terminalSourceDegreeBound_of_smallerLR hTr hRed hIrr hCore hk hD)

/-- The main conditional finiteness theorem with the weaker numerical P2 input.
This is the concrete counterpart of `PairData.finite_lrStretch_of_leastFailure_inputs`.
We use the unconditional Stage-I equivalence, including its positive-coefficient guard. -/
theorem finite_lrStretch_of_reciprocalReduction_inputs
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (hCore : ReducibleBranch) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  apply (finite_lrStretch_iff_exists_lrDim_le' hk).mpr
  obtain ⟨D, hD⟩ :=
    exists_lrDim_bound_of_reciprocalReduction_inputs hRec hTr hRed hIrr hCore k hk
  exact ⟨D, fun lam μ ν hcoeff ↦ hD ⟨lam, μ, ν⟩ hcoeff⟩

end StretchedLRFiniteness.Skeleton
