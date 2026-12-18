/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeInterior
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeLowerCoefficient
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Unconditional stretching finiteness at coefficient two -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace LittlewoodRichardson

/-- A stable negative pair has unequal source and target dimensions. -/
theorem Pair.IsStableNegative.source_ne_target {p : Pair} (hp : p.IsStableNegative) :
    p.source ≠ p.target := by
  intro heq
  have he := hp.1.1
  rw [← heq] at he
  have hs := hp.2.2.2.1
  rw [srcDeg, he] at hs
  lia

/-- Every reduced pair has coefficient at least three, including pairs
unrelated to any chosen LR realization. -/
theorem three_le_coeff_of_reduced (p : Pair) (hp : p.IsReduced) : 3 ≤ p.coeff := by
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨D⟩ := exists_factorEulerDecomposition
    (factorDeterminantalSpanningInput_of_globalSpanning hDW) p hp
  let F := D.primes
  have hpos : 0 < F.count := by
    by_contra! h
    let _ : IsEmpty (Fin F.count) := ⟨fun i => by have := i.isLt; lia⟩
    apply hp.2.2.2.1.1
    funext v
    exact (D.source_sum v).symm.trans (Finset.sum_of_isEmpty _)
  let i : Fin F.count := ⟨0, hpos⟩
  obtain ⟨b, hs, ht, hb, hab, hbc, _⟩ :=
    mixed_component_rank D.indexing hp.1.1 (F.irreducible i)
      ⟨(F.generic_irreducible i).not_isUnit, (F.flip_generic_irreducible i).not_isUnit⟩
      ((Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)).trans F.factorization.symm.dvd)
  have ha : p.source = p.source - b + b := funext fun v => (Nat.sub_add_cancel (hs v)).symm
  have hc : p.target = b + (p.target - b) := (add_sub_dim_eq ht).symm
  apply (coeff_bounds_of_reduced_common_image p hp _ _ _ ha hc hb hab hbc).1
  by_contra! hz
  rw [hz.1, zero_add] at ha
  rw [hz.2, add_zero] at hc
  exact hp.1.source_ne_target (ha.trans hc.symm)

/-- The exact lower-coefficient input for the coefficient-three reduction. -/
theorem smallerLRBound_three_one : SmallerLRBound 3 1 := by
  apply smallerLRBound_three_one_of_no_reduced_two
  intro q hq hk _ _
  have := three_le_coeff_of_reduced q hq
  lia

/-- Ordinary LR triples of coefficient two have dimension at most one. -/
theorem lrDim_le_one_of_coeff_two (lam μ ν : YoungDiagram)
    (h : lrStretch lam μ ν 1 = 2) : lrDim lam μ ν ≤ 1 := by
  exact smallerLRBound_three_one ⟨lam, μ, ν⟩ (by change 0 < lrStretch lam μ ν 1; lia)
    (by change lrStretch lam μ ν 1 < 3; lia)

/-- Unconditional finiteness of the positive stretching functions at two. -/
theorem finite_lrStretch_two :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = 2}.Finite := by
  exact (finite_lrStretch_iff_exists_lrDim_le' (k := 2) (by decide)).mpr
    ⟨1, lrDim_le_one_of_coeff_two⟩

/-- No stable negative three-arm pair has coefficient two. -/
theorem no_stableNegative_coefficient_two (p : ThreeArmPair)
    (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 2) : False := by
  apply no_stableNegative_coefficient_two_of_no_reduced _ p hp hk
  intro q hq hqk _ _
  have := three_le_coeff_of_reduced q hq
  lia

/-- Only the connecting matrix construction on the irreducible branch is
needed for the minimum-degree bound at three. -/
theorem coefficient_three_minDegree_of_irreducible_connecting
    (hcert : ∀ q : Pair, q.IsReduced → q.coeff = 3 → q.DetIrreducible →
      HasLRSubpairRealizations q → TwoSidedNumericalTerminalCertificate q →
        Nonempty (AffineConnectingCertificate q.sourceDegree q.coeff) ∨
          Nonempty (AffineConnectingCertificate q.targetDegree q.coeff))
    (p : ThreeArmPair) (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 3) :
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ 2 := by
  apply coefficient_three_minDegree_of_connecting_certificates smallerLRBound_three_one _ p hp hk
  intro q hq hqk
  exact hcert q hq hqk (detIrreducible_of_reduced_small_coefficient q hq hqk.le)

end StretchedLRFiniteness.Skeleton
