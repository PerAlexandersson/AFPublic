/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.Bridges
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.CoreLemma1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Core lemma 1 for reduced pairs

## Main declarations

* `ReducedDeterminant.squarefree_geometricGeneric_of_unitSquarefree`: geometric generic
  squarefreeness from squarefreeness of nonzero unit sections.
* `ReducedDeterminant.isUnit_gcd_of_unitGcdOne`: a reduced pair removes only a unit.
* `ReducedDeterminant.multiple_eq_one_of_primitive_target`: the residual character is
  primitive for a sincere source and primitive target, once the removed gcd is a unit.
* `coreLemma1_reduced`: both conclusions of core lemma 1 for a reduced pair, under
  determinantal spanning.

Source: companion `core-lemma-1`, read in the reduced setting of
`core-reduction-to-a-pair-of-determinants`. The existing `CoreLemma1` proposition in
`Inputs.lean` has no reduced-pair hypotheses; we do not assert that stronger proposition.
For reduced pairs the character exclusion follows from primitivity of the target and
triangularity of the acyclic Euler matrix, without the slot-specialization argument.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

section Generic

variable {σ τ : Type}

/-- Independent target coordinates do not create polynomial relations. -/
theorem atGenericTarget_injective :
    Function.Injective (atGenericTarget (σ := σ) (τ := τ)) := by
  let R := MvPolynomial τ ℂ
  let F := FractionRing R
  have he : MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ F))
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
        (algebraMap R F (MvPolynomial.X j)))) =
      (MvPolynomial.map (algebraMap R F)).comp
        (MvPolynomial.sumAlgEquiv ℂ σ τ).toRingEquiv.toRingHom := by
    ext a : 1
    · ext c : 1
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      change algebraMap ℂ (MvPolynomial σ F) c =
        MvPolynomial.map (algebraMap R F)
          (MvPolynomial.sumAlgEquiv ℂ σ τ (MvPolynomial.C c))
      rw [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.map_C,
        MvPolynomial.algebraMap_apply]
      change MvPolynomial.C (algebraMap ℂ F c) =
        MvPolynomial.C (algebraMap R F (MvPolynomial.C c))
      exact congrArg MvPolynomial.C (IsScalarTower.algebraMap_apply ℂ R F c)
    · cases a <;> simp
  change Function.Injective (MvPolynomial.eval₂Hom _ _)
  rw [he]
  exact (MvPolynomial.map_injective _ (IsFractionRing.injective R F)).comp
    (MvPolynomial.sumAlgEquiv ℂ σ τ).injective

/-- The two-step geometric generic specialization is the same evaluation map with
coefficients directly in the algebraic closure. -/
theorem atGeometricGenericTarget_eq_eval₂ (P : MvPolynomial (σ ⊕ τ) ℂ) :
    atGeometricGenericTarget P =
      MvPolynomial.eval₂Hom (algebraMap ℂ _)
        (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
          (algebraMap (FractionRing (MvPolynomial τ ℂ)) _
            (algebraMap (MvPolynomial τ ℂ) _ (MvPolynomial.X j))))) P := by
  let F := FractionRing (MvPolynomial τ ℂ)
  let K := AlgebraicClosure F
  have he : (MvPolynomial.map (σ := σ) (algebraMap F K)).comp
      (MvPolynomial.eval₂Hom (algebraMap ℂ _)
        (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
          (algebraMap (MvPolynomial τ ℂ) F (MvPolynomial.X j))))) =
      MvPolynomial.eval₂Hom (algebraMap ℂ _)
        (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
          (algebraMap F K (algebraMap (MvPolynomial τ ℂ) F (MvPolynomial.X j))))) := by
    ext a : 1
    · ext c : 1
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        MvPolynomial.algebraMap_apply]
      change MvPolynomial.map (algebraMap F K) (MvPolynomial.C (algebraMap ℂ F c)) =
        MvPolynomial.C (algebraMap ℂ K c)
      rw [MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply ℂ F K]
    · cases a <;> simp
  exact congrArg (fun f ↦ f P) he

end Generic

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- A genuine determinant gcd forces the joint determinant to be nonzero. -/
theorem determinantPolynomial_ne_zero : determinantPolynomial P.indexing ≠ 0 := by
  obtain ⟨B, hB⟩ := P.exists_nonzero_evaluation
  intro h
  apply hB
  have he := congrArg (MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (arrowCoords β β ℂ B j)))) h
  have hc : MvPolynomial.C.comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar α) ℂ) := by ext; simp
  simpa only [determinantPolynomial, MvPolynomial.eval₂Hom_map_hom,
    hc, schofieldPolyLeft, map_zero] using he

/-- The geometric generic joint determinant is nonzero. -/
theorem geometricGeneric_determinant_ne_zero :
    atGeometricGenericTarget (determinantPolynomial P.indexing) ≠ 0 := by
  intro h
  have hmap := MvPolynomial.map_injective (σ := RepVar α)
    (algebraMap (TargetFunctionField β) (TargetAlgebraicClosure β))
    (algebraMap (TargetFunctionField β) (TargetAlgebraicClosure β)).injective
  apply P.determinantPolynomial_ne_zero
  apply atGenericTarget_injective
  apply hmap
  simpa only [atGeometricGenericTarget, atGenericTarget, map_zero] using h

/-- The first conclusion of core lemma 1 only needs squarefree unit sections.
It holds without sincerity, gcd one, primitivity, stability or determinantal spanning. -/
theorem squarefree_geometricGeneric_of_unitSquarefree (hsq : unitSquarefree α β) :
    Squarefree (atGeometricGenericTarget P.polynomial) := by
  have hdet : Squarefree (atGeometricGenericTarget (determinantPolynomial P.indexing)) := by
    rw [atGeometricGenericTarget_eq_eval₂]
    apply MvPolynomial.squarefree_eval₂_of_squarefree_specializations
    · intro y hy
      let B : CoordRep ℂ Q β := (arrowCoords β β ℂ).symm y
      have he : MvPolynomial.eval₂Hom MvPolynomial.C
          (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j)))
          (determinantPolynomial P.indexing) = schofieldPolyLeft P.indexing B := by
        unfold determinantPolynomial schofieldPolyLeft
        rw [MvPolynomial.eval₂Hom_map_hom]
        have hc : MvPolynomial.C.comp (Int.castRingHom ℂ) =
            Int.castRingHom (MvPolynomial (RepVar α) ℂ) := by ext; simp
        rw [hc]
        simp [B]
      rw [he] at hy ⊢
      exact hsq _ (schofieldPolyLeft_mem_semiInvariants P.indexing B) hy
    · rw [← atGeometricGenericTarget_eq_eval₂]
      exact P.geometricGeneric_determinant_ne_zero
  have hd : P.polynomial ∣ determinantPolynomial P.indexing :=
    ⟨MvPolynomial.rename Sum.inl P.gcd, P.factorization.trans (mul_comm _ _)⟩
  apply hdet.squarefree_of_dvd
  exact map_dvd (MvPolynomial.map (algebraMap (TargetFunctionField β)
    (TargetAlgebraicClosure β)))
    (map_dvd (MvPolynomial.eval₂Hom _ _) hd)

/-- Spanning by the prescribed target determinants turns the complete-space gcd-one
hypothesis into the assertion that the removed gcd is a unit. -/
theorem isUnit_gcd_of_unitGcdOne {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : Sincere α) (hDS : DeterminantalSpanning ℂ α) (hgcd : unitGcdOne α β) :
    IsUnit P.gcd := by
  by_contra hu
  obtain ⟨f, hf, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hu P.isGcd.1
  obtain ⟨s, hs, hfs⟩ := hgcd f hf
  apply hfs
  clear hfs
  rw [Reduction.source_span_of_sincere_acyclic hQ
    (fun i ↦ Nat.ne_of_gt (ha i)) hDS P.indexing] at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨B, rfl⟩ := hs
    exact hfg.trans (P.isGcd.2.1 B)
  | zero => exact dvd_zero f
  | add s t _ _ hs ht => exact dvd_add hs ht
  | smul c s _ hs =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hs _

/-- For a sincere source, a unit gcd and primitive target force every positive integral
multiple presentation of the residual character to have multiplier one. -/
theorem multiple_eq_one_of_primitive_target {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : Sincere α) (hb : PrimitiveDimension β) (hg : IsUnit P.gcd)
    (γ χ : Q → ℤ) (M : ℕ) (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) : M = 1 := by
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hg
  have hγ0 : γ = 0 := eq_zero_of_C_mem_semiInvariants (isUnit_iff_ne_zero.mp hc)
    (he ▸ hγ) ha
  have heuler : eulerWeightRight β = M • χ := by
    ext i
    have hi := hw i (Nat.ne_of_gt (ha i))
    simpa [hγ0] using hi
  exact hb.2 M (exists_nsmul_of_eulerWeightRight_eq_nsmul hQ β χ M heuler)

end ReducedDeterminant

/-- Core lemma 1 in the faithful reduced setting. The two conclusions have the same
shape as `CoreLemma1`; only the missing reduced-pair and spanning hypotheses are added.
In fact the character conclusion holds since its multiplier is necessarily one. -/
theorem coreLemma1_reduced (p : Pair) (hp : p.IsReduced)
    (hDS : DeterminantalSpanning ℂ p.source) (P : ReducedDeterminant p.source p.target) :
    Squarefree (atGeometricGenericTarget P.polynomial) ∧
      ∀ (γ χ : p.quiver.Vertex → ℤ) (M : ℕ),
        P.gcd ∈ semiInvariants ℂ p.source γ → 0 < M → PrimitiveWeight p.source χ →
        (∀ i, p.source i ≠ 0 →
          eulerWeightRight p.target i - γ i = (M : ℤ) * χ i) →
        ∀ L : ℕ, 0 < L → L < M →
          ¬ ∃ f : MvPolynomial (RepVar p.source) (TargetFunctionField p.target),
            f ∣ atGenericTarget P.polynomial ∧
              f ∈ semiInvariants (TargetFunctionField p.target) p.source (L • χ) := by
  have ha := hp.2.1
  have hb := hp.2.2.2.2.1
  have hgcd := hp.2.2.2.2.2.1
  have hsq := hp.2.2.2.2.2.2.1
  have hQ : IsAcyclicBy p.quiver.height := p.quiver.increasing
  refine ⟨P.squarefree_geometricGeneric_of_unitSquarefree hsq, ?_⟩
  intro γ χ M hγ _ _ hw L hL hLM
  have hM := P.multiple_eq_one_of_primitive_target hQ ha hb
    (P.isUnit_gcd_of_unitGcdOne hQ ha hDS hgcd) γ χ M hγ hw
  have : False := by lia
  exact this.elim

end StretchedLRFiniteness.Skeleton
