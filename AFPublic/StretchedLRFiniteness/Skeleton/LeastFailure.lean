/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.ByContra
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs

/-!
# Least-failure induction for LR finiteness

We isolate the numerical bookkeeping from the geometric inputs. `PairData` allows arbitrary
positive pairs and marks the terminal stable negative pairs occurring in reciprocal
factorization. All five inputs are propositions passed to theorems; none is an assumption.

## Main declarations

* `PairData`: coefficients, two degrees, reciprocal symmetry, and the branch predicates.
* `ReciprocalReduction`, `DegreeTransfer`, `ReducedPairExists`, `IrreducibleBranch`,
  `ReducibleBranch`: the five numerical inputs.
* `exists_degree_bound`: every positive coefficient has a uniform source-degree bound.
* `exists_two_sided_degree_bound`: the same bound can control both degrees.
* `finite_lrStretch_of_leastFailure_inputs`: the Stage-I bridge, with an explicit dictionary.

Sources: the LR-finiteness companion, `reciprocal-theorem-1`,
`reduction-the-reduced-pair-used-in-the-final-argument`,
`albanese-consequences-for-lr-finiteness`, and `core-completion-of-the-argument`.
The reciprocal-reduction input is the numerical consequence of factorization, rather than a
formalization of the factorization itself. Likewise `ReducibleBranch` is the conclusion of the
completion argument, pending the separate algebraic assembly of that argument.
-/

@[expose] public section

namespace StretchedLRFiniteness.Skeleton

/-- The abstract data used by the least-failing-coefficient argument. Degrees are natural
numbers; terminal pairs represent the stable negative pairs of `reciprocal-theorem-1`.
The reciprocal operation may include passage to the opposite quiver. -/
structure PairData where
  Pair : Type*
  coeff : Pair → ℕ
  srcDeg : Pair → ℕ
  tgtDeg : Pair → ℕ
  swap : Pair → Pair
  swap_swap : Function.Involutive swap
  coeff_swap : ∀ p, coeff (swap p) = coeff p
  srcDeg_swap : ∀ p, srcDeg (swap p) = tgtDeg p
  IsTerminal : Pair → Prop
  IsReduced : Pair → Prop
  DetIrreducible : Pair → Prop

namespace PairData

variable (S : PairData)

/-- A source-degree bound at one coefficient. -/
def DegreeBound (k D : ℕ) : Prop :=
  ∀ p, S.coeff p = k → S.srcDeg p ≤ D

/-- A common bound at all smaller positive coefficients; the coefficient zero is excluded. -/
def SmallerDegreeBound (k D : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < k → S.DegreeBound j D

/-- A source-degree bound on the terminal stable negative pairs at one coefficient. -/
def TerminalDegreeBound (k D : ℕ) : Prop :=
  ∀ p, S.IsTerminal p → S.coeff p = k → S.srcDeg p ≤ D

/-- H1: the numerical consequence of `reciprocal-theorem-1` and the fixed-degree finiteness
argument. At a least failure, bounded terminal degrees would bound every source degree.
The smaller-coefficient bound also bounds reciprocal degrees by `coeff_swap`. -/
def ReciprocalReduction : Prop :=
  ∀ k D B, 1 ≤ k → S.SmallerDegreeBound k D → S.TerminalDegreeBound k B →
    ∃ E, S.DegreeBound k E

/-- H2: `moduli-theorem-4`, on terminal stable negative pairs. No monotonicity of `C` is
assumed: the proof takes a maximum over the finite interval of possible target degrees. -/
def DegreeTransfer : Prop :=
  ∃ C : ℕ → ℕ, ∀ p, S.IsTerminal p →
    S.srcDeg p ≤ C (S.tgtDeg p) * (S.coeff p - 1) ^ 2

/-- H3: the reduced-pair construction in
`reduction-the-reduced-pair-used-in-the-final-argument`. Once both degrees exceed a threshold
depending on the coefficient and the smaller-coefficient bound, replacement preserves the
coefficient and does not decrease either degree. -/
def ReducedPairExists : Prop :=
  ∀ k D, 1 ≤ k → S.SmallerDegreeBound k D → ∃ R, ∀ p,
    S.IsTerminal p → S.coeff p = k → R < S.srcDeg p → R < S.tgtDeg p →
      ∃ q, S.coeff q = k ∧ S.IsReduced q ∧
        S.srcDeg p ≤ S.srcDeg q ∧ S.tgtDeg p ≤ S.tgtDeg q

/-- H4: `albanese-consequences-for-lr-finiteness`. In the irreducible branch one of the two
stretching degrees of a reduced pair is bounded in terms of its coefficient. -/
def IrreducibleBranch : Prop :=
  ∀ k, 1 ≤ k → ∃ A, ∀ p, S.coeff p = k → S.IsReduced p →
    S.DetIrreducible p → min (S.srcDeg p) (S.tgtDeg p) ≤ A

/-- H5: the conclusion needed from `core-completion-of-the-argument`. A reduced pair with
both degrees sufficiently large cannot have a reducible determinant. This proposition is an
explicit remaining input, not a consequence of the abstract argument. -/
def ReducibleBranch : Prop :=
  ∀ k, 1 ≤ k → ∃ B, ∀ p, S.coeff p = k → S.IsReduced p →
    B < S.srcDeg p → B < S.tgtDeg p → S.DetIrreducible p

/-- Finitely many smaller positive coefficients have a common bound, including when
`k = 1`, where there are no smaller positive coefficients. -/
theorem exists_smaller_degree_bound {k : ℕ}
    (h : ∀ j, j < k → 1 ≤ j → ∃ D, S.DegreeBound j D) :
    ∃ D, S.SmallerDegreeBound k D := by
  classical
  let b : Fin k → ℕ := fun j ↦
    if hj : 1 ≤ j.val then Classical.choose (h j.val j.isLt hj) else 0
  refine ⟨Finset.univ.sup b, ?_⟩
  intro j hj hjk p hp
  have hbound : S.DegreeBound j (b ⟨j, hjk⟩) := by
    dsimp [b]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (h j hjk hj)
  exact (hbound p hp).trans (Finset.le_sup (Finset.mem_univ (⟨j, hjk⟩ : Fin k)))

/-- Degree transfer turns a bound for one of the two degrees into a source-degree bound.
Taking a finite maximum avoids an unwarranted monotonicity assumption on `C`. -/
theorem DegreeTransfer.exists_source_bound (h : S.DegreeTransfer) (k T : ℕ) :
    ∃ E, ∀ p, S.IsTerminal p → S.coeff p = k →
      min (S.srcDeg p) (S.tgtDeg p) ≤ T → S.srcDeg p ≤ E := by
  classical
  obtain ⟨C, hC⟩ := h
  let M := (Finset.range (T + 1)).sup C
  refine ⟨max T (M * (k - 1) ^ 2), ?_⟩
  intro p hp hpk hmin
  rcases min_le_iff.mp hmin with hs | ht
  · exact hs.trans (le_max_left _ _)
  · have hCM : C (S.tgtDeg p) ≤ M :=
      Finset.le_sup (Finset.mem_range.mpr (by lia))
    have hb := hC p hp
    rw [hpk] at hb
    exact (hb.trans (Nat.mul_le_mul_right _ hCM)).trans (le_max_right _ _)

/-- At a least failing coefficient, the two determinant branches exclude terminal pairs
with both degrees large. This is the numerical content of the end of the companion. -/
theorem terminal_degree_bound_of_smaller
    (hTr : S.DegreeTransfer) (hRed : S.ReducedPairExists)
    (hIrr : S.IrreducibleBranch) (hCore : S.ReducibleBranch)
    {k D : ℕ} (hk : 1 ≤ k) (hD : S.SmallerDegreeBound k D) :
    ∃ E, S.TerminalDegreeBound k E := by
  obtain ⟨R, hR⟩ := hRed k D hk hD
  obtain ⟨A, hA⟩ := hIrr k hk
  obtain ⟨B, hB⟩ := hCore k hk
  obtain ⟨E, hE⟩ := hTr.exists_source_bound S k (max R (max A B))
  refine ⟨E, fun p hp hpk ↦ hE p hp hpk ?_⟩
  by_contra hmin
  obtain ⟨q, hqk, hq, hsq, htq⟩ := hR p hp hpk (by lia) (by lia)
  have hirq := hB q hqk hq (by lia) (by lia)
  have hm := hA q hqk hq hirq
  lia

/-- Strong induction on the positive coefficient implements the least-failure argument.
For coefficient one the smaller-coefficient hypothesis is empty; no bound at zero is used. -/
theorem exists_degree_bound
    (hRec : S.ReciprocalReduction) (hTr : S.DegreeTransfer)
    (hRed : S.ReducedPairExists) (hIrr : S.IrreducibleBranch)
    (hCore : S.ReducibleBranch) :
    ∀ k, 1 ≤ k → ∃ D, S.DegreeBound k D := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨D, hD⟩ := S.exists_smaller_degree_bound ih
    obtain ⟨E, hE⟩ := S.terminal_degree_bound_of_smaller hTr hRed hIrr hCore hk hD
    exact hRec k D E hk hD hE

/-- Reciprocity upgrades the source bound to a simultaneous bound for both degrees. -/
theorem exists_two_sided_degree_bound
    (hRec : S.ReciprocalReduction) (hTr : S.DegreeTransfer)
    (hRed : S.ReducedPairExists) (hIrr : S.IrreducibleBranch)
    (hCore : S.ReducibleBranch) {k : ℕ} (hk : 1 ≤ k) :
    ∃ D, ∀ p, S.coeff p = k → S.srcDeg p ≤ D ∧ S.tgtDeg p ≤ D := by
  obtain ⟨D, hD⟩ := S.exists_degree_bound hRec hTr hRed hIrr hCore k hk
  refine ⟨D, fun p hp ↦ ⟨hD p hp, ?_⟩⟩
  have hs := hD (S.swap p) ((S.coeff_swap p).trans hp)
  rwa [S.srcDeg_swap] at hs

/-- An explicit numerical dictionary suffices to pass from abstract degree bounds to the
Stage-I LR dimension bound. No representation-theoretic dictionary is proved here. -/
def LRDictionary : Prop :=
  ∀ lam μ ν : YoungDiagram, 1 ≤ LittlewoodRichardson.lrStretch lam μ ν 1 →
    ∃ p, S.coeff p = LittlewoodRichardson.lrStretch lam μ ν 1 ∧
      LittlewoodRichardson.lrDim lam μ ν ≤ S.srcDeg p

/-- Conditional LR finiteness, using the abstract numerical inputs and an explicit
coefficient-and-dimension dictionary. The final step is the unconditional Stage-I theorem
`LittlewoodRichardson.finite_lrStretch_iff_exists_lrDim_le'`. -/
theorem finite_lrStretch_of_leastFailure_inputs
    (hDict : S.LRDictionary) (hRec : S.ReciprocalReduction) (hTr : S.DegreeTransfer)
    (hRed : S.ReducedPairExists) (hIrr : S.IrreducibleBranch)
    (hCore : S.ReducibleBranch) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ LittlewoodRichardson.lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  apply (LittlewoodRichardson.finite_lrStretch_iff_exists_lrDim_le' hk).mpr
  obtain ⟨D, hD⟩ := S.exists_degree_bound hRec hTr hRed hIrr hCore k hk
  refine ⟨D, ?_⟩
  intro lam μ ν hcoeff
  obtain ⟨p, hp, hdim⟩ := hDict lam μ ν (hcoeff.symm ▸ hk)
  exact hdim.trans (hD p (hp.trans hcoeff))

end PairData

end StretchedLRFiniteness.Skeleton
