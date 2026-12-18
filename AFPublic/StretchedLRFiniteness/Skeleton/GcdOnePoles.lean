/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CovariantPoles
public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourceSquarefree
public import AFPublic.StretchedLRFiniteness.Skeleton.TransferCover
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.StretchedLRFiniteness.Skeleton.AvoidRigidFactors
import AFPublic.StretchedLRFiniteness.Skeleton.FewComponents
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Degree transfer with gcd one on both sides -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

/-- At any covering level, gcd one on the source provides all matrix
values at a twist controlled by the reciprocal stretching function. -/
theorem exists_covariantValues_eq_top_of_unitGcdOne (p : Pair) (hp : p.IsStableNegative)
    (ha : Sincere p.source) (hg : unitGcdOne p.source p.target) {m : ℕ} (hm : 0 < m)
    (τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target)
    (hc : CoversRay τ (eulerWeightLeft p.source)) :
    ∃ B : CoordRep ℂ p.quiver.Vertex p.target,
      IsDimensionStable (eulerWeightLeft p.source) B ∧
        covariantValues (m • p.source) B (2 * circ ℂ (m • p.source) p.target) = ⊤ := by
  let a := m • p.source
  have ha' : Sincere a := fun i => Nat.mul_pos hm (ha i)
  have hg' := unitGcdOne_nsmul hp.1 ha hg m hm
  have hs := ((pair_isStableNegative_iff_shared p).mp hp).2.2.2.1
  obtain ⟨B, hB, hI, hfree⟩ := exists_avoiding_rigid_factors_independent τ ha' hg' hs
  have he : (arrowCoords p.target p.target ℂ).symm (arrowCoords _ _ ℂ B) = B :=
    LinearEquiv.symm_apply_apply _ _
  rw [he, ← eulerWeightLeft_eq_coordLeftEulerWeight] at hB
  have hpt := (mem_eulerRay_iff_semistable (positivePairIndexing hp.1) B).mpr hB.isSemistable
  obtain ⟨A, hA⟩ := (hc _).mp hpt
  have hne : schofieldDet τ A B ≠ 0 := by
    rw [← eval_schofieldPolyRight]
    exact hA
  have hn : schofieldPolyLeft τ B ≠ 0 := by
    intro hz
    exact hne ((eval_schofieldPolyLeft τ A B).symm.trans (by rw [hz, map_zero]))
  have hdet : determinantPolynomial τ ≠ 0 := by
    intro hz
    apply hn
    rw [← specializeRight_determinantPolynomial, hz, map_zero]
  have hsq := squarefree_of_independent_target τ ha' hg' hdet B hI
  obtain ⟨r, f, hr, hf, he⟩ := exists_few_source_components τ ha' B hn hfree
  have hstable : IsDimensionStable (leftEulerWeight (m • p.source)) B := by
    change IsDimensionStable (eulerWeightLeft (m • p.source)) B
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, coordLeftEulerWeight_nsmul]
    exact (isDimensionStable_nsmul_character_iff _ _ hm).mpr hB
  have ht := covariantValues_eq_top_of_components τ A B hne hstable ha' hsq f hf he
  refine ⟨B, hB, top_unique ?_⟩
  rw [← ht]
  exact monotone_covariantValues τ hne (by lia)

/-- The trace inequality `eq:tracebound` for one pair. Its right hand side is
a single evaluation of the reciprocal ray, with index determined by that ray. -/
theorem source_degree_le_of_bilateral_gcdOne (p : Pair) (hp : p.IsStableNegative)
    (ha : Sincere p.source) (hb : Sincere p.target)
    (hgs : unitGcdOne p.source p.target) (hgt : characterGcdOne p.target (eulerWeightLeft p.source))
    {m : ℕ} (hm : 0 < m) (τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target)
    (hc : CoversRay τ (eulerWeightLeft p.source)) :
    let H := fun j : ℕ ↦ circ ℂ (j • p.source) p.target
    (m : ℤ) ^ 2 * (srcDeg p.source - 1) ≤ (H ((2 * H m + 2) * m) : ℤ) := by
  obtain ⟨B, _, hB⟩ := exists_covariantValues_eq_top_of_unitGcdOne p hp ha hgs hm τ hc
  exact source_degree_le_of_gcdOne_trace_span hp.1 ha hb hgt m _ hm (by positivity) τ hc
    (spansOppositeBlocks_of_covariantValue τ B _ fun T => (show T ∈
      covariantValues (m • p.source) B _ from hB.symm ▸ Submodule.mem_top))

open LittlewoodRichardson in
/-- Uniform P3 for sincere stable negative pairs with both unit gcds
one and a known covering level. No primitivity or irreducibility is required. -/
theorem source_bound_of_bilateral_gcdOne {k : ℕ} (hk : 1 ≤ k) (d m : ℕ) (hm : 0 < m) :
    ∃ E : ℕ, ∀ p : Pair, p.IsStableNegative → p.coeff = k → p.targetDegree ≤ d →
      Sincere p.source → Sincere p.target → HasLRSubpairRealizations p →
      unitGcdOne p.source p.target → characterGcdOne p.target (eulerWeightLeft p.source) →
      ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) → p.sourceDegree ≤ E := by
  let level (F : ℕ+ → ℕ) : ℕ+ := ⟨(2 * F ⟨m, hm⟩ + 2) * m, by positivity⟩
  obtain ⟨E, hE⟩ := ((finite_lrStretch_of_lrDim_le' hk d).image (fun F ↦ F (level F))).bddAbove
  refine ⟨E + 1, ?_⟩
  intro p hp hpk ht ha hb hLR hgs hgt τ hc
  obtain ⟨lam, μ, ν, hv, hl, hf⟩ := exists_reciprocal_stretch p hp hpk hLR ht
  let F (n : ℕ+) := lrStretch lam μ ν n
  have hu : F (level F) ≤ E := hE ⟨F, ⟨lam, μ, ν, rfl, hv, hl⟩, rfl⟩
  have he := (hf _ (level F).pos).symm.trans_le hu
  simp only [level, F, PNat.mk_coe, hf m hm] at he
  have hs := source_degree_le_of_bilateral_gcdOne p hp ha hb hgs hgt hm τ hc
  have h₁ : 1 ≤ (m : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 m hm
  have := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hp.2.2.2.1.le)
  unfold Pair.sourceDegree
  lia

/-- The remaining P3 case has a fixed divisor on the source but none
on the target. Only a source degree bound is needed. -/
@[expose] def FixedSourceBound : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D → ∀ d m : ℕ, 0 < m →
    ∃ E : ℕ, ∀ p : Pair, FreshReductionState p → Sincere p.source → Sincere p.target →
      PrimitiveDimension p.target → characterGcdOne p.target (eulerWeightLeft p.source) →
      ¬ unitGcdOne p.source p.target → ¬ p.DetIrreducible → p.coeff = k →
      p.targetDegree = d → D < p.sourceDegree →
      ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) → p.sourceDegree ≤ E

/-- After removing target fixed factors, the pole argument applies
unless a source fixed factor remains. -/
theorem reducibleCoverBound_of_fixedSourceBound (h : FixedSourceBound) : ReducibleCoverBound := by
  intro k D hk hD d m hm
  obtain ⟨N, hN⟩ := h k D hk hD d m hm
  obtain ⟨E, hE⟩ := source_bound_of_bilateral_gcdOne (k := k) (by lia) d m hm
  obtain ⟨C, hC⟩ := source_degree_le_cover_power (k := k) (by lia) d
  refine ⟨max D (max N (max E (C * m ^ d + 2))), ?_⟩
  intro p M _ _ _ _ hpk hpd _ τ hc
  by_cases hl : D < p.sourceDegree
  · obtain ⟨q, hq, ha, hb, hp, hg, hkq, hs, ht, hcov⟩ :=
      exists_gcdOne_with_cover p M (D := D) (by rwa [hpk]) hl
        ((coversRay_iff_levelCover hm τ).mp hc)
    have hqk := hkq.trans hpk
    have hqd := ht.trans hpd
    have hLR := hasLRSubpairRealizations_of_allPositive q hq.all_positive_lr
    obtain ⟨σ⟩ := exists_schofieldIndex_nsmul hq.stable_negative.1.1 m
    have hr := (coversRay_iff_levelCover hm σ).mpr hcov
    by_cases hi : q.DetIrreducible
    · have hu := hC q hq.stable_negative ha hb hp hqk hLR hi (by lia) m hm σ hr
      lia
    by_cases hgs : unitGcdOne q.source q.target
    · have hu := hE q hq.stable_negative hqk hqd.le ha hb hLR hgs hg σ hr
      lia
    have hu := hN q hq ha hb hp hg hgs hi hqk hqd (hl.trans_le hs) σ hr
    lia
  lia

end StretchedLRFiniteness.Skeleton
