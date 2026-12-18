/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DeterminantIncidence
public import AFPublic.StretchedLRFiniteness.Skeleton.DerivativeObstruction
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.UniqueRelation
import AFPublic.Shared.RingTheory.MvPolynomial.AbsoluteIrreducibilitySpecialization
import AFPublic.Shared.RingTheory.MvPolynomial.PrincipalEvaluation
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Relations on the geometric generic determinant

In the absence of an interior component all mixed primes have the same
rank locus closure. The geometric generic determinant then gives a single
equation over the algebraic closure of the target function field.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ} {n : ℕ}

local notation "T" => TargetFunctionField b
local notation "K" => TargetAlgebraicClosure b

variable {F : Type} [Field F] [Algebra ℂ F]

/-- At any independent target the pairing stays irreducible over the
coefficient field, which may contain additional parameters. -/
theorem irreducible_pairing_of_independent_target
    (f : Fin (n + 1) → MvPolynomial (RepVar a) ℂ)
    (g : Fin (n + 1) → MvPolynomial (RepVar b) ℂ)
    (hir : Irreducible (atGeometricGenericTarget
      (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))))
    (y : RepVar b → F) (hy : AlgebraicIndependent ℂ y) :
    Irreducible (∑ i, aeval y (g i) • MvPolynomial.map (algebraMap ℂ F) (f i)) := by
  let R := MvPolynomial (RepVar b) ℂ
  let P := ∑ i, C (g i) * MvPolynomial.map (C : ℂ →+* R) (f i)
  have he : MvPolynomial.map (algebraMap R T) P =
      atGenericTarget (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) := by
    rw [← genericRight_eq_atGenericTarget]
    unfold P
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_C, map_map, map_mul, genericRight_rename_inl, genericRight_rename_inr,
      mul_comm]
    rfl
  have hp : Irreducible (MvPolynomial.map ((algebraMap T K).comp (algebraMap R T)) P) := by
    rw [← map_map, he]
    exact hir
  obtain ⟨s, hs, hspec⟩ := MvPolynomial.exists_away_irreducible_map R T K (RepVar a) P hp
  let ψ := (aeval (R := ℂ) y).toRingHom
  have hu : IsUnit (ψ s) := isUnit_iff_ne_zero.mpr fun hz =>
    hs (hy.eq_zero_of_aeval_eq_zero s hz)
  let φ : Localization.Away s →+* F := IsLocalization.Away.lift (g := ψ) s hu
  have hφ : φ.comp (algebraMap R (Localization.Away s)) = ψ :=
    IsLocalization.Away.lift_comp (g := ψ) s hu
  have h := hspec F φ
  rw [hφ] at h
  convert h using 1
  unfold P
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hem : ψ.comp C = algebraMap ℂ F := by
    ext z
    simp [ψ]
  rw [map_mul, map_C, map_map, hem, smul_eq_C_mul]
  rfl

/-- With no interior component we obtain dual bases at arbitrary coefficient
and an irreducible equation even over the algebraic closure of the target field. -/
theorem exists_geometric_pairing_of_no_interior (hp : Pair.IsReduced ⟨Q, a, b⟩)
    (hi : ¬ InteriorMixedComponent ⟨Q, a, b⟩) :
    ∃ (n : ℕ) (τ : AIdx a b ≃ VIdx a b)
      (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ a (eulerWeightRight b)))
      (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ b (eulerWeightLeft a))),
      Pair.coeff ⟨Q, a, b⟩ = n + 1 ∧
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val ∧
      Irreducible (atGeometricGenericTarget (determinantPolynomial τ)) := by
  let p : Pair := ⟨Q, a, b⟩
  obtain ⟨⟨τ, hir⟩, _⟩ := detIrreducible_and_comparable_of_no_interior p hp hi
  have hg := geometric_determinant_irreducible τ hp.2.1 hp.2.2.2.2.1 hir
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  have hpos := three_le_coeff_of_reduced p hp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p.coeff ≠ 0 by lia)
  have he : ∃ (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ a (eulerWeightRight b)))
      (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ b (eulerWeightLeft a))),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val := by
    change p.coeff = n + 1 at hn
    rw [← hn]
    exact exists_evaluation_bases (determinantPolynomial τ)
      ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
      ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  obtain ⟨B, E, h⟩ := he
  exact ⟨n, τ, B, E, hn, h, hg⟩

/-- On a determinant fiber of codimension one above an independent target
there is only the determinant relation among the source sections. In
particular, omitting the first section leaves an independent family. -/
theorem independent_tail_on_geometric_fiber
    (τ : AIdx a b ≃ VIdx a b)
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ a (eulerWeightRight b)))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ b (eulerWeightLeft a)))
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hir : Irreducible (atGeometricGenericTarget (determinantPolynomial τ)))
    (y : RepVar b → F) (hy : AlgebraicIndependent ℂ y)
    {L : Type} [Field L] [Algebra F L] [Algebra ℂ L] [IsScalarTower ℂ F L]
    (x : RepVar a → L) (j : RepVar a)
    (hx : AlgebraicIndependent F (fun i : {i : RepVar a // i ≠ j} => x i))
    (hz : ∑ i, algebraMap F L (aeval y (E i).val) * aeval x (B i).val = 0)
    (c : Fin n → F) (hc : ∑ i, aeval x (B i.succ).val * algebraMap F L (c i) = 0) :
    ∀ i, c i = 0 := by
  let w := fun i => aeval y (E i).val
  have hw : w 0 ≠ 0 := by
    intro h
    exact E.ne_zero 0 (Subtype.ext (hy.eq_zero_of_aeval_eq_zero _ h))
  rw [he] at hir
  have hp := irreducible_pairing_of_independent_target (fun i => (B i).val)
    (fun i => (E i).val) hir y hy
  have hm (r : MvPolynomial (RepVar a) ℂ) :
      aeval x (MvPolynomial.map (algebraMap ℂ F) r) = aeval x r := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℂ F L]
    rfl
  apply eq_zero_of_dvd_semiInvariant_tail Q.increasing B w hw c
  apply dvd_of_aeval_eq_zero_of_independent_complement x j hx hp
  · simp only [map_sum, smul_eq_C_mul, map_mul, aeval_C, hm]
    exact hz
  · simp only [map_sum, smul_eq_C_mul, map_mul, aeval_C, hm]
    simpa only [mul_comm] using hc

end StretchedLRFiniteness.Skeleton
