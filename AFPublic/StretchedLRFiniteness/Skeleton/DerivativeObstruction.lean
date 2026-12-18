/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DerivativeDegree
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplitGrowth
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Mixed components and derivative obstructions above the degree bound -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial AlgebraicGeometry

/-- Every Schofield determinant indexing gives an irreducible common factor of the
first coefficients on the generic Ext-zero target extension chart. -/
@[expose] def DerivativeObstruction (p : Pair) : Prop :=
  ∃ c : p.quiver.Vertex → ℕ, p.target = p.source + c ∧ genericExt p.source c ℂ = 0 ∧
    ∀ τ : AIdx p.source (p.source + c) ≃ VIdx p.source (p.source + c),
      ∃ f : MvPolynomial (AIdx c p.source) (ChartDiagonalField ℂ p.source c),
        Irreducible f ∧ ∀ w, f ∣ (evalLeftLine (diagonalSource ℂ p.source c) w
          (chartExtensionRestriction ℂ p.source c) (determinantPolynomial τ)).coeff 1

/-- On each Ext-zero extension chart it suffices to control the common
factor degree or the opposite degree. One determinant indexing suffices. -/
@[expose] def ChartDivisorBound (p : Pair) (E : ℕ) : Prop :=
  ∀ c : p.quiver.Vertex → ℕ, p.target = p.source + c → genericExt p.source c ℂ = 0 →
    ∃ τ : AIdx p.source (p.source + c) ≃ VIdx p.source (p.source + c),
      ∀ f, DerivativeDivisor p.source c τ f → min f.totalDegree p.targetDegree ≤ E

/-- Adding the dimension budget for the first coefficients to the
divisor bound controls the smaller of the two degrees. -/
theorem DerivativeObstruction.min_degree_le {p : Pair} {E : ℕ}
    (h : DerivativeObstruction p) (hp : p.IsReduced) (hu : ChartDivisorBound p E) :
    min p.sourceDegree p.targetDegree ≤ E + (p.coeff - 1) := by
  obtain ⟨c, he, hExt, _⟩ := h
  rcases p with ⟨Q, a, b⟩
  change Q.Vertex → ℕ at c
  change b = a + c at he
  subst b
  obtain ⟨τ, hτ⟩ := hu c rfl hExt
  obtain ⟨f, hf, hd⟩ := exists_large_derivative_divisor hp hExt τ
  have := hτ f hf
  lia

private theorem derivativeObstruction_of_eq_add (p : Pair) (hp : p.IsReduced)
    (hdeg : p.coeff - 1 < p.sourceDegree) (c : p.quiver.Vertex → ℕ)
    (he : p.target = p.source + c) (hExt : genericExt p.source c ℂ = 0) :
    DerivativeObstruction p := by
  rcases p with ⟨Q, a, b⟩
  change Q.Vertex → ℕ at c
  change b = a + c at he
  subst b
  exact ⟨c, rfl, hExt, exists_irreducible_common_derivative_factor hp hExt hdeg⟩

/-- A reduced pair with both degrees above the coefficient minus one has a mixed
component of interior rank or a derivative obstruction in one orientation. -/
theorem interiorMixedComponent_or_derivativeObstruction (p : Pair) (hp : p.IsReduced)
    (hdeg : p.coeff - 1 < min p.sourceDegree p.targetDegree) :
    InteriorMixedComponent p ∨ DerivativeObstruction p ∨
      DerivativeObstruction (reciprocalPair p) := by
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
  have hf := F.irreducible i
  have hm : JointMixed (F.factor i) :=
    ⟨(F.generic_irreducible i).not_isUnit, (F.flip_generic_irreducible i).not_isUnit⟩
  have hd : F.factor i ∣ determinantPolynomial D.indexing :=
    (Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)).trans F.factorization.symm.dvd
  obtain ⟨b, hs, ht, hb, hab, hbc, hcl, _⟩ := mixed_component_rank D.indexing hp.1.1 hf hm hd
  have hsource : p.source = p.source - b + b :=
    funext fun v => (Nat.sub_add_cancel (hs v)).symm
  have htarget : p.target = b + (p.target - b) := (add_sub_dim_eq ht).symm
  by_cases ha : p.source - b = 0
  · have he : p.source = b := by simpa only [ha, zero_add] using hsource
    refine Or.inr (Or.inl (derivativeObstruction_of_eq_add p hp
      (hdeg.trans_le (min_le_left _ _)) (p.target - b) ?_ ?_))
    · rw [he]
      exact htarget
    · simpa only [he] using hbc
  by_cases hc : p.target - b = 0
  · have he : p.target = b := by simpa only [hc, add_zero] using htarget
    let c : (reciprocalPair p).quiver.Vertex → ℕ := fun i => (p.source - b) i.unop
    have hdeg' : (reciprocalPair p).coeff - 1 < (reciprocalPair p).sourceDegree := by
      rw [reciprocalPair_coeff, reciprocalPair_sourceDegree]
      exact hdeg.trans_le (min_le_right _ _)
    have he' : (reciprocalPair p).target = (reciprocalPair p).source + c := by
      funext i
      change p.source i.unop = p.target i.unop + (p.source - b) i.unop
      rw [he, add_comm]
      exact congrFun hsource i.unop
    have hExt : genericExt (reciprocalPair p).source c ℂ = 0 := by
      have hab' : genericExt (p.source - b) p.target ℂ = 0 := by simpa only [he] using hab
      exact Reduction.genericExt_opposite_eq_zero hab'
    exact Or.inr (Or.inr (derivativeObstruction_of_eq_add (reciprocalPair p)
      (reciprocalPair_reduced p hp) hdeg' c he' hExt))
  exact Or.inl ⟨D.indexing, F.factor i, b, hf, hm, hd, hs, ht, ha, hb, hc, hab, hbc, hcl⟩

end StretchedLRFiniteness.Skeleton
