/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.DerivativeSpan
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDominance
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeInterior
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The derivative image on the target extension family -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

/-- A mixed component identifies the generic Ext vanishing needed to
restrict the target when the source dimension is the smaller one. -/
theorem genericExt_eq_zero_of_reduced_injective
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ ≤ 3) :
    genericExt a c ℂ = 0 := by
  let p : Pair := ⟨Q, a, a + c⟩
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
  have he : b = a := by
    apply le_antisymm hs
    rcases no_interior_of_reduced_small_coefficient p hp hk _ _ _ ha hc hb hab hbc with h | h
    · rw [h, zero_add] at ha
      exact ha.le
    · rw [h, add_zero] at hc
      exact le_self_add.trans_eq hc
  change genericExt b (a + c - b) ℂ = 0 at hbc
  rwa [he, show a + c - a = c by ext i; simp] at hbc

private theorem target_range_gcd {k : ℕ} [NeZero k] {θ : Q.Vertex → ℤ}
    (B : Module.Basis (Fin k) ℂ (semiInvariants ℂ (a + c) θ))
    (hExt : genericExt a c ℂ = 0) (hgcd : characterGcdOne (a + c) θ)
    (d : MvPolynomial (AIdx c a) (ChartDiagonalField ℂ a c))
    (hd : ∀ g ∈ LinearMap.range (Fintype.linearCombination (ChartDiagonalField ℂ a c)
      (fun i => chartExtensionRestriction ℂ a c (B i))), d ∣ g) : IsUnit d := by
  let V := semiInvariants ℂ (a + c) θ
  have hV : V ≠ ⊥ := by
    intro hz
    exact B.ne_zero 0 (Subtype.ext (show (B 0).val = 0 from hz.le (B 0).property))
  apply chartExtensionRestriction_common_divisor_isUnit θ
    (chartDiagonal_surjective_of_genericExt_eq_zero hExt) hV hgcd d
  intro f hf
  have he := congrArg V.subtype (B.sum_repr ⟨f, hf⟩)
  rw [map_sum] at he
  change d ∣ chartExtensionRestriction ℂ a c (V.subtype ⟨f, hf⟩)
  rw [← he, map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [map_smul, smul_eq_C_mul, map_mul, Submodule.subtype_apply]
  apply dvd_mul_of_dvd_right
  apply hd
  rw [Fintype.range_linearCombination]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- The complete source sections define a dominant map to affine space. -/
@[expose] def SourceUnitDominant (p : Pair) : Prop :=
  ∀ B : Module.Basis (Fin p.coeff) ℂ (semiInvariants ℂ p.source (eulerWeightRight p.target)),
    AlgebraicIndependent ℂ (fun i => (B i).val)

theorem sourceUnitDominant_three (p : Pair) (hp : p.IsReduced) (hk : p.coeff = 3) :
    SourceUnitDominant p := by
  unfold SourceUnitDominant
  rw [hk]
  exact algebraicIndependent_three_of_squarefree hp.2.1 hp.2.2.2.2.2.2.1

/-- The derivative range, the nonzero kernel vector, and gcd one hold for the
same restriction map. The remaining matrix comparison concerns exactly the
displayed determinant line, with no variation of its second argument. -/
theorem exists_target_derivative_range_of_dominant {k : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = k)
    (hExt : genericExt a c ℂ = 0) (hdom : SourceUnitDominant ⟨Q, a, a + c⟩)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    let F := ChartDiagonalField ℂ a c
    ∃ (L : (Fin k → F) →ₗ[F] MvPolynomial (AIdx c a) F) (z : Fin k → F),
      z ≠ 0 ∧ L z = 0 ∧
      Set.range (fun w => (evalLeftLine (diagonalSource ℂ a c) w
        (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) =
          (LinearMap.range L : Set (MvPolynomial (AIdx c a) F)) ∧
      ∀ d : MvPolynomial (AIdx c a) F, (∀ g ∈ LinearMap.range L, d ∣ g) → IsUnit d := by
  let p : Pair := ⟨Q, a, a + c⟩
  have hk₀ := three_le_coeff_of_reduced _ hp
  let _ : NeZero k := ⟨by lia⟩
  unfold SourceUnitDominant at hdom
  rw [hk] at hdom
  let F := ChartDiagonalField ℂ a c
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  have hb : ∃ (B : Module.Basis (Fin k) ℂ (semiInvariants ℂ a (eulerWeightRight (a + c))))
      (D : Module.Basis (Fin k) ℂ (semiInvariants ℂ (a + c) (eulerWeightLeft a))),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val := by
    rw [← hk]
    exact exists_evaluation_bases (determinantPolynomial τ)
      ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
      ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  obtain ⟨B, D, he⟩ := hb
  let v := diagonalSource ℂ a c
  let ψ := chartExtensionRestriction ℂ a c
  let L := Fintype.linearCombination F (fun i => ψ (D i))
  have hv : Function.Injective (aeval (R := ℂ) v) := diagonalSource_aeval_injective
  refine ⟨L, fun i => aeval v (B i).val, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply B.ne_zero 0
    apply Subtype.ext
    apply hv
    rw [Submodule.coe_zero, map_zero (aeval (R := ℂ) v)]
    exact congrFun hz 0
  · exact diagonalSource_pairing_zero hp.2.2.2.1.1 τ (fun i => (B i).val)
      (fun i => (D i).val) he
  · refine range_coeff_one_evalLeftLine _ (fun i => (B i).val) (fun i => (D i).val)
      he v hv (AlgebraicGeometry.exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent
        _ (hdom B)) ψ ?_
    intro t
    simp [ψ, chartExtensionRestriction, chartGenericMap, chartCoefficientEquiv]
    rfl
  · exact target_range_gcd D hExt hp.2.2.2.2.2.2.2.1

/-- At three the generic Ext and dominance conditions both follow from reducedness. -/
theorem exists_target_derivative_range
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = 3)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    let F := ChartDiagonalField ℂ a c
    ∃ (L : (Fin 3 → F) →ₗ[F] MvPolynomial (AIdx c a) F) (z : Fin 3 → F),
      z ≠ 0 ∧ L z = 0 ∧
      Set.range (fun w => (evalLeftLine (diagonalSource ℂ a c) w
        (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) =
          (LinearMap.range L : Set (MvPolynomial (AIdx c a) F)) ∧
      ∀ d : MvPolynomial (AIdx c a) F, (∀ g ∈ LinearMap.range L, d ∣ g) → IsUnit d :=
  exists_target_derivative_range_of_dominant hp hk
    (genericExt_eq_zero_of_reduced_injective hp hk.le) (sourceUnitDominant_three _ hp hk) τ

end StretchedLRFiniteness.Skeleton
