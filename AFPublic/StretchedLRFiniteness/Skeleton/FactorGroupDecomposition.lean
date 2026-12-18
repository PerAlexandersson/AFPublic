/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Construction
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.SquarefreeProducts
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Mixed prime factors of a reduced universal determinant -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

section PolynomialMaps

variable {σ τ : Type}

/-- The shared localization map agrees with the existing generic-target convention. -/
theorem genericRight_eq_atGenericTarget (f : MvPolynomial (σ ⊕ τ) ℂ) :
    MvPolynomial.genericRight f = atGenericTarget f := by
  rw [MvPolynomial.genericRight_eq_eval₂]
  rfl

end PolynomialMaps

section FixedQuiver

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ}

/-- Fixing the target in the joint polynomial gives its source determinant. -/
theorem specializeRight_determinantPolynomial (τ : AIdx α β ≃ VIdx α β)
    (B : CoordRep ℂ Q β) :
    MvPolynomial.specializeRight (arrowCoords β β ℂ B) (determinantPolynomial τ) =
      schofieldPolyLeft τ B := by
  unfold MvPolynomial.specializeRight determinantPolynomial schofieldPolyLeft
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : MvPolynomial.C.comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar α) ℂ) := by ext; simp
  rw [hc]

/-- Swapping variable blocks and fixing the new right block gives the target determinant. -/
theorem specializeRight_flip_determinantPolynomial (τ : AIdx α β ≃ VIdx α β)
    (A : CoordRep ℂ Q α) :
    MvPolynomial.specializeRight (arrowCoords α α ℂ A)
      (MvPolynomial.rename Sum.swap (determinantPolynomial τ)) = targetDeterminant τ A := by
  unfold MvPolynomial.specializeRight determinantPolynomial targetDeterminant
  rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
  have hc : MvPolynomial.C.comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar β) ℂ) := by ext; simp
  rw [hc]
  congr 2
  funext i
  cases i <;> rfl

/-- Positivity provides a nonzero determinant specialization. -/
theorem determinantPolynomial_ne_zero_of_positive (τ : AIdx α β ≃ VIdx α β)
    (hp : IsPositivePair α β) : determinantPolynomial τ ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_nonzero_targetDeterminant τ hp
  intro hz
  apply hA
  rw [← specializeRight_flip_determinantPolynomial τ A, hz, map_zero, map_zero]

/-- The universal determinant is a source semi-invariant at the generic target. -/
theorem generic_determinant_mem_semiInvariants (τ : AIdx α β ≃ VIdx α β) :
    atGenericTarget (determinantPolynomial τ) ∈
      semiInvariants (TargetFunctionField β) α (eulerWeightRight β) := by
  have he : atGenericTarget (determinantPolynomial τ) =
      schofieldPolyLeft τ (ReducedDeterminant.genericTarget (β := β)) := by
    unfold atGenericTarget determinantPolynomial schofieldPolyLeft
    rw [MvPolynomial.eval₂Hom_map_hom]
    have hc : (algebraMap ℂ (MvPolynomial (RepVar α) (TargetFunctionField β))).comp
        (Int.castRingHom ℂ) = Int.castRingHom _ := by ext; simp
    rw [hc]
    simp [ReducedDeterminant.genericTarget]
  rw [he]
  exact schofieldPolyLeft_mem_semiInvariants τ _

/-- The same joint determinant has the positive left Euler character on the target. -/
theorem generic_flip_determinant_mem_semiInvariants (τ : AIdx α β ≃ VIdx α β) :
    atGenericTarget (MvPolynomial.rename Sum.swap (determinantPolynomial τ)) ∈
      semiInvariants (TargetFunctionField α) β (eulerWeightLeft α) := by
  classical
  have he : atGenericTarget (MvPolynomial.rename Sum.swap (determinantPolynomial τ)) =
      Reduction.schofieldPolyRight τ (ReducedDeterminant.genericTarget (β := α)) := by
    unfold atGenericTarget determinantPolynomial Reduction.schofieldPolyRight
    rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
    have hc : (algebraMap ℂ (MvPolynomial (RepVar β) (TargetFunctionField α))).comp
        (Int.castRingHom ℂ) = Int.castRingHom _ := by ext; simp
    rw [hc]
    congr 2
    funext i
    cases i <;> simp [ReducedDeterminant.genericTarget]
  have hw : Reduction.coordLeftEulerWeight α = eulerWeightLeft α := by
    funext i
    exact Reduction.coordLeftEulerWeight_eq_eulerForm α i
  rw [he, ← hw]
  exact Reduction.schofieldPolyRight_mem_semiInvariants τ _

/-- A generic source-character identity specializes at every complex target point,
including points where the factor becomes zero. The identity first descends through
the injective coefficient map and then specializes along coefficient evaluation. -/
theorem specializeRight_mem_semiInvariants_of_generic {ν : Type} {θ : Q → ℤ}
    {f : MvPolynomial (RepVar α ⊕ ν) ℂ}
    (hf : atGenericTarget f ∈
      semiInvariants (FractionRing (MvPolynomial ν ℂ)) α θ) (y : ν → ℂ) :
    MvPolynomial.specializeRight y f ∈ semiInvariants ℂ α θ := by
  let R := MvPolynomial ν ℂ
  let K := FractionRing R
  let q := MvPolynomial.sumAlgEquiv ℂ (RepVar α) ν f
  have hbase : (algebraMap R K).comp MvPolynomial.C = algebraMap ℂ K := by
    ext c
    exact (IsScalarTower.algebraMap_apply ℂ R K c).symm
  have hqmap : MvPolynomial.map (algebraMap R K) q = atGenericTarget f := by
    simpa only [MvPolynomial.genericRight, RingHom.comp_apply, RingHom.coe_coe, q] using
      genericRight_eq_atGenericTarget f
  have hq : MvPolynomial.HasPolynomialCharacter MvPolynomial.C (gaugeSubstitution α)
      (fun g ↦ (weightCharacter θ g : ℂ)) q := by
    apply MvPolynomial.HasPolynomialCharacter.of_map (algebraMap R K)
      (IsFractionRing.injective R K)
    rw [hbase, hqmap]
    exact hasPolynomialCharacter_of_mem_semiInvariants (algebraMap ℂ K) hf
  have hspecial := hq.map (MvPolynomial.eval y)
  have hebase : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hebase] at hspecial
  change MvPolynomial.HasPolynomialCharacter (RingHom.id ℂ) (gaugeSubstitution α)
    (fun g ↦ (weightCharacter θ g : ℂ))
    (MvPolynomial.map (MvPolynomial.eval y) (MvPolynomial.sumAlgEquiv ℂ (RepVar α) ν f))
      at hspecial
  rw [← MvPolynomial.specializeRight_eq_map_sumAlgEquiv] at hspecial
  intro g
  have hg := hspecial g
  change MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i ↦ MvPolynomial.map (RingHom.id ℂ) (gaugeSubstitution α g i))
    (MvPolynomial.specializeRight y f) = _ at hg
  simp only [MvPolynomial.map_id, RingHom.id_apply] at hg
  have he : MvPolynomial.eval₂Hom MvPolynomial.C (gaugeSubstitution α g) =
      (matrixGaugePullback (matricesOfLinearGauge g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [gaugeSubstitution]
  rw [he] at hg
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hg
  rw [matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at hg
  simpa only [MvPolynomial.smul_eq_C_mul] using hg

/-- The shared polynomial evaluation span is the usual source determinant span. -/
theorem sourceEvaluationSpan_determinantPolynomial (τ : AIdx α β ≃ VIdx α β) :
    MvPolynomial.sourceEvaluationSpan (determinantPolynomial τ) =
      Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B) := by
  apply congrArg (Submodule.span ℂ)
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    let B : CoordRep ℂ Q β := (arrowCoords β β ℂ).symm y
    refine ⟨B, ?_⟩
    change schofieldPolyLeft τ B = MvPolynomial.specializeRight y (determinantPolynomial τ)
    have he : arrowCoords β β ℂ B = y := LinearEquiv.apply_symm_apply _ y
    simpa only [he] using (specializeRight_determinantPolynomial τ B).symm
  · rintro ⟨B, rfl⟩
    exact ⟨arrowCoords β β ℂ B, specializeRight_determinantPolynomial τ B⟩

/-- The shared target evaluation span is the usual target determinant span. -/
theorem targetEvaluationSpan_determinantPolynomial (τ : AIdx α β ≃ VIdx α β) :
    MvPolynomial.targetEvaluationSpan (determinantPolynomial τ) =
      Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A) := by
  apply congrArg (Submodule.span ℂ)
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    let A : CoordRep ℂ Q α := (arrowCoords α α ℂ).symm x
    refine ⟨A, ?_⟩
    change targetDeterminant τ A = MvPolynomial.specializeRight x
      (MvPolynomial.rename Sum.swap (determinantPolynomial τ))
    have he : arrowCoords α α ℂ A = x := LinearEquiv.apply_symm_apply _ x
    simpa only [he] using (specializeRight_flip_determinantPolynomial τ A).symm
  · rintro ⟨A, rfl⟩
    exact ⟨arrowCoords α α ℂ A, specializeRight_flip_determinantPolynomial τ A⟩

/-- Divisibility is preserved throughout a polynomial span. -/
theorem dvd_of_mem_span_of_dvd {σ X : Type*} (f : MvPolynomial σ ℂ)
    (s : X → MvPolynomial σ ℂ) (hs : ∀ x, f ∣ s x)
    {p : MvPolynomial σ ℂ} (hp : p ∈ Submodule.span ℂ (Set.range s)) : f ∣ p := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨x, rfl⟩ := hp; exact hs x
  | zero => exact dvd_zero f
  | add p q _ _ hp hq => exact dvd_add hp hq
  | smul c p _ hp =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hp _

/-- The gcd of the complete source space is the gcd of the source evaluations once
fixed-dimension determinantal spanning has been supplied. -/
theorem source_evaluation_gcdOne_of_span (τ : AIdx α β ≃ VIdx α β)
    (hspan : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
      schofieldPolyLeft τ B) = semiInvariants ℂ α (eulerWeightRight β))
    (hgcd : unitGcdOne α β) (f : MvPolynomial (RepVar α) ℂ) (hf : Irreducible f) :
    ∃ y : RepVar β → ℂ, ¬ f ∣ MvPolynomial.specializeRight y (determinantPolynomial τ) := by
  obtain ⟨s, hs, hfs⟩ := hgcd f hf
  by_contra hn
  push Not at hn
  apply hfs
  rw [← hspan] at hs
  apply dvd_of_mem_span_of_dvd f _ ?_ hs
  intro B
  simpa only [specializeRight_determinantPolynomial] using hn (arrowCoords β β ℂ B)

/-- The reciprocal complete-space gcd condition excludes every pure target factor. -/
theorem target_evaluation_gcdOne_of_span (τ : AIdx α β ≃ VIdx α β)
    (hspan : Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦
      targetDeterminant τ A) = semiInvariants ℂ β (eulerWeightLeft α))
    (hgcd : characterGcdOne β (eulerWeightLeft α))
    (f : MvPolynomial (RepVar β) ℂ) (hf : Irreducible f) :
    ∃ x : RepVar α → ℂ, ¬ f ∣ MvPolynomial.specializeRight x
      (MvPolynomial.rename Sum.swap (determinantPolynomial τ)) := by
  obtain ⟨s, hs, hfs⟩ := hgcd f hf
  by_contra hn
  push Not at hn
  apply hfs
  rw [← hspan] at hs
  apply dvd_of_mem_span_of_dvd f _ ?_ hs
  intro A
  simpa only [specializeRight_flip_determinantPolynomial] using hn (arrowCoords α α ℂ A)

/-- Distinct mixed factors together with their two integral gauge characters.
No choice of dimension-vector lift or split evaluation assertion is hidden here. -/
structure CharacterPrimeFactorization (τ : AIdx α β ≃ VIdx α β)
    extends MvPolynomial.MixedPrimeFactorization (determinantPolynomial τ) where
  sourceWeight : Fin count → Q → ℤ
  targetWeight : Fin count → Q → ℤ
  source_character : ∀ i, atGenericTarget (factor i) ∈
    semiInvariants (TargetFunctionField β) α (sourceWeight i)
  target_character : ∀ i, atGenericTarget (MvPolynomial.rename Sum.swap (factor i)) ∈
    semiInvariants (TargetFunctionField α) β (targetWeight i)

/-- The first blueprint layer, under exactly the two fixed-dimension spans.
Squarefreeness removes multiplicities; bilateral gcd one removes pure factors;
localization then permits the connected-group prime-factor theorem on both sides. -/
theorem exists_characterPrimeFactorization (τ : AIdx α β ≃ VIdx α β)
    (hp : IsPositivePair α β) (hgs : unitGcdOne α β)
    (hss : unitSquarefree α β) (hgt : characterGcdOne β (eulerWeightLeft α))
    (hst : characterSquarefree β (eulerWeightLeft α))
    (hs : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
      schofieldPolyLeft τ B) = semiInvariants ℂ α (eulerWeightRight β))
    (ht : Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦
      targetDeterminant τ A) = semiInvariants ℂ β (eulerWeightLeft α)) :
    Nonempty (CharacterPrimeFactorization τ) := by
  classical
  have hC := determinantPolynomial_ne_zero_of_positive τ hp
  have hsf : ∀ y : RepVar β → ℂ,
      MvPolynomial.specializeRight y (determinantPolynomial τ) ≠ 0 →
        Squarefree (MvPolynomial.specializeRight y (determinantPolynomial τ)) := by
    intro y hy
    let B : CoordRep ℂ Q β := (arrowCoords β β ℂ).symm y
    have he : arrowCoords β β ℂ B = y := LinearEquiv.apply_symm_apply _ y
    rw [← he, specializeRight_determinantPolynomial] at hy ⊢
    exact hss _ (schofieldPolyLeft_mem_semiInvariants τ B) hy
  have htf : ∀ x : RepVar α → ℂ,
      MvPolynomial.specializeRight x
        (MvPolynomial.rename Sum.swap (determinantPolynomial τ)) ≠ 0 →
      Squarefree (MvPolynomial.specializeRight x
        (MvPolynomial.rename Sum.swap (determinantPolynomial τ))) := by
    intro x hx
    let A : CoordRep ℂ Q α := (arrowCoords α α ℂ).symm x
    have he : arrowCoords α α ℂ A = x := LinearEquiv.apply_symm_apply _ x
    have hw : Reduction.coordLeftEulerWeight α = eulerWeightLeft α := by
      funext i
      exact Reduction.coordLeftEulerWeight_eq_eulerForm α i
    rw [← he, specializeRight_flip_determinantPolynomial] at hx ⊢
    exact hst _ (by simpa only [targetDeterminant, Reduction.schofieldPolyRight, hw] using
      Reduction.schofieldPolyRight_mem_semiInvariants τ A) hx
  obtain ⟨F⟩ := MvPolynomial.exists_mixedPrimeFactorization hC hsf htf
    (source_evaluation_gcdOne_of_span τ hs hgs)
    (target_evaluation_gcdOne_of_span τ ht hgt)
  have hdiv (i : Fin F.count) : F.factor i ∣ determinantPolynomial τ :=
    (Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)).trans F.factorization.symm.dvd
  have hsrc (i) : ∃ θ, atGenericTarget (F.factor i) ∈
      semiInvariants (TargetFunctionField β) α θ := by
    apply exists_weight_of_irreducible_dvd (generic_determinant_mem_semiInvariants τ)
    · exact fun hz ↦ hC (atGenericTarget_injective (hz.trans (map_zero _).symm))
    · simpa only [genericRight_eq_atGenericTarget] using F.generic_irreducible i
    · exact map_dvd (MvPolynomial.eval₂Hom _ _) (hdiv i)
  have htar (i) : ∃ θ, atGenericTarget (MvPolynomial.rename Sum.swap (F.factor i)) ∈
      semiInvariants (TargetFunctionField α) β θ := by
    apply exists_weight_of_irreducible_dvd (generic_flip_determinant_mem_semiInvariants τ)
    · intro hz
      have he := atGenericTarget_injective (hz.trans (map_zero _).symm)
      exact hC ((MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
        (he.trans (map_zero _).symm))
    · simpa only [genericRight_eq_atGenericTarget] using F.flip_generic_irreducible i
    · exact map_dvd (MvPolynomial.eval₂Hom _ _) (map_dvd (MvPolynomial.rename Sum.swap)
        (hdiv i))
  choose θ hθ using hsrc
  choose η hη using htar
  exact ⟨{ F with
    sourceWeight := θ
    targetWeight := η
    source_character := hθ
    target_character := hη }⟩

section WeightBookkeeping

variable {K : Type*} [Field K] [Infinite K]

/-- A nonzero polynomial has a unique gauge weight on a sincere representation space. -/
theorem weight_eq_of_mem_semiInvariants_of_sincere (ha : Sincere α)
    {θ η : Q → ℤ} {s : MvPolynomial (RepVar α) K}
    (hs : s ∈ semiInvariants K α θ) (ht : s ∈ semiInvariants K α η) (hs0 : s ≠ 0) :
    θ = η := by
  have hw : ∀ g : GaugeGroup K Q (fun i ↦ Fin (α i) → K),
      weightCharacter θ g = weightCharacter η g := by
    intro g
    apply Units.ext
    apply MvPolynomial.C_injective
    apply mul_right_cancel₀ hs0
    simpa only [MvPolynomial.smul_eq_C_mul] using (hs g).symm.trans (ht g)
  exact funext fun i ↦ support_eq_of_weightCharacter_eq hw i (Nat.ne_of_gt (ha i))

/-- The weight of an associated product is the sum of its factor weights. -/
theorem sum_weights_eq_of_associated_prod {I : Type*} [Fintype I] (ha : Sincere α)
    {θ : Q → ℤ} {s : MvPolynomial (RepVar α) K}
    (hs : s ∈ semiInvariants K α θ) (hs0 : s ≠ 0)
    (f : I → MvPolynomial (RepVar α) K) (w : I → Q → ℤ)
    (hf : ∀ i, f i ∈ semiInvariants K α (w i)) (hprod : Associated s (∏ i, f i)) :
    ∑ i, w i = θ := by
  classical
  have hm (J : Finset I) : (∏ i ∈ J, f i) ∈ semiInvariants K α (∑ i ∈ J, w i) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one_mem_semiInvariants
    | @insert i J hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_semiInvariants (hf i) ih
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated hprod
  have hs' : s ∈ semiInvariants K α (∑ i, w i) := by
    rw [hc, ← MvPolynomial.smul_eq_C_mul]
    exact (semiInvariants K α _).smul_mem (c : K) (hm Finset.univ)
  exact weight_eq_of_mem_semiInvariants_of_sincere ha hs' hs hs0

/-- Acyclicity excludes irreducible invariants of weight zero. -/
theorem not_irreducible_of_mem_zero_weight {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {s : MvPolynomial (RepVar α) K} (hs : s ∈ semiInvariants K α 0) :
    ¬ Irreducible s := by
  intro hirr
  change s ∈ (semiInvariants K α 0 : Set _) at hs
  rw [semiInvariants_zero_eq_range_C hQ] at hs
  obtain ⟨c, hc⟩ := hs
  have hc0 : c ≠ 0 := by
    intro hz
    exact hirr.ne_zero (by rw [← hc, hz, map_zero])
  exact hirr.not_isUnit (hc ▸ hc0.isUnit.map MvPolynomial.C)

omit [Infinite K] in
/-- Multiplication of complete character spaces lands in the sum character space. -/
theorem prod_semiInvariants_le {I : Type*} [Fintype I] (w : I → Q → ℤ) :
    (∏ i, semiInvariants K α (w i)) ≤ semiInvariants K α (∑ i, w i) := by
  classical
  suffices ∀ J : Finset I, (∏ i ∈ J, semiInvariants K α (w i)) ≤
      semiInvariants K α (∑ i ∈ J, w i) from this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact Submodule.one_le.mpr one_mem_semiInvariants
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Submodule.mul_le.mpr fun _ hp _ hq ↦ mul_mem_semiInvariants hp (ih hq)

end WeightBookkeeping

namespace CharacterPrimeFactorization

variable {τ : AIdx α β ≃ VIdx α β} (F : CharacterPrimeFactorization τ)

/-- The source weights sum to the original right Euler character. -/
theorem sourceWeight_sum (ha : Sincere α) (hC : determinantPolynomial τ ≠ 0) :
    ∑ i, F.sourceWeight i = eulerWeightRight β := by
  apply sum_weights_eq_of_associated_prod ha (generic_determinant_mem_semiInvariants τ)
    (fun hz ↦ hC (atGenericTarget_injective (hz.trans (map_zero _).symm)))
    (fun i ↦ atGenericTarget (F.factor i)) F.sourceWeight F.source_character
  have he := F.factorization.map (MvPolynomial.eval₂Hom
    (algebraMap ℂ (MvPolynomial (RepVar α) (TargetFunctionField β)))
    (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
      (algebraMap (MvPolynomial (RepVar β) ℂ) (TargetFunctionField β)
        (MvPolynomial.X j)))))
  simpa only [map_prod, atGenericTarget, AlgHom.coe_toRingHom] using he

/-- The target weights sum to the original positive left Euler character. -/
theorem targetWeight_sum (hb : Sincere β) (hC : determinantPolynomial τ ≠ 0) :
    ∑ i, F.targetWeight i = eulerWeightLeft α := by
  apply sum_weights_eq_of_associated_prod hb (generic_flip_determinant_mem_semiInvariants τ)
    (fun hz ↦ hC ((MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
      ((atGenericTarget_injective (hz.trans (map_zero _).symm)).trans (map_zero _).symm)))
    (fun i ↦ atGenericTarget (MvPolynomial.rename Sum.swap (F.factor i)))
    F.targetWeight F.target_character
  have he := (F.factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)).map
    (MvPolynomial.eval₂Hom
      (algebraMap ℂ (MvPolynomial (RepVar β) (TargetFunctionField α)))
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
        (algebraMap (MvPolynomial (RepVar α) ℂ) (TargetFunctionField α)
          (MvPolynomial.X j)))))
  simpa only [map_prod, atGenericTarget, AlgHom.coe_toRingHom] using he

/-- Determinantal spanning over the target function field realizes each source
character by a nonnegative dimension. Acyclicity makes every such dimension nonzero. -/
theorem exists_groupTarget {height : Q → ℕ} (hQ : IsAcyclicBy height) (ha : Sincere α)
    (hDS : DeterminantalSpanning (TargetFunctionField β) α) :
    ∃ b : Fin F.count → Q → ℕ,
      (∀ i, F.sourceWeight i = eulerWeightRight (b i)) ∧ ∀ i, b i ≠ 0 := by
  classical
  have hex (i : Fin F.count) : ∃ b : Q → ℕ, F.sourceWeight i = eulerWeightRight b := by
    have hne : semiInvariants (TargetFunctionField β) α (F.sourceWeight i) ≠ ⊥ := by
      intro hz
      have hm := F.source_character i
      rw [hz, Submodule.mem_bot] at hm
      apply (F.generic_irreducible i).ne_zero
      simpa only [genericRight_eq_atGenericTarget] using hm
    obtain ⟨b, _, hw, _⟩ := hDS _ hne
    exact ⟨b, funext fun v ↦ hw v (Nat.ne_of_gt (ha v))⟩
  choose b hb using hex
  refine ⟨b, hb, fun i hz ↦ ?_⟩
  have hm := F.source_character i
  rw [hb i, hz, eulerWeightRight_zero] at hm
  exact not_irreducible_of_mem_zero_weight hQ hm
    (by simpa only [genericRight_eq_atGenericTarget] using F.generic_irreducible i)

/-- Source-weight additivity and triangularity give the target dimension sum. -/
theorem groupTarget_sum {height : Q → ℕ} (hQ : IsAcyclicBy height) (ha : Sincere α)
    (hC : determinantPolynomial τ ≠ 0) (b : Fin F.count → Q → ℕ)
    (hb : ∀ i, F.sourceWeight i = eulerWeightRight (b i)) : ∑ i, b i = β := by
  have he (J : Finset (Fin F.count)) :
      eulerWeightRight (∑ i ∈ J, b i) = ∑ i ∈ J, eulerWeightRight (b i) := by
    classical
    induction J using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, eulerWeightRight_zero]
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, eulerWeightRight_add, ih]
  apply Reduction.eulerWeightRight_injective_of_acyclic hQ
  rw [he Finset.univ, ← F.sourceWeight_sum ha hC]
  exact Finset.sum_congr rfl fun i _ ↦ (hb i).symm

/-- The multiplication of source factor spaces fills the complete source unit space.
The image contains every determinant evaluation, and weights give the reverse inclusion. -/
theorem source_unit_eq_prod (ha : Sincere α) (hC : determinantPolynomial τ ≠ 0)
    (hs : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B) =
      semiInvariants ℂ α (eulerWeightRight β)) :
    semiInvariants ℂ α (eulerWeightRight β) =
      ∏ i, semiInvariants ℂ α (F.sourceWeight i) := by
  apply le_antisymm
  · rw [← hs, ← sourceEvaluationSpan_determinantPolynomial]
    exact MvPolynomial.sourceEvaluationSpan_le_prod_of_associated_prod _ F.factor _
      F.factorization fun i y ↦ specializeRight_mem_semiInvariants_of_generic
        (F.source_character i) y
  · rw [← F.sourceWeight_sum ha hC]
    exact prod_semiInvariants_le F.sourceWeight

/-- The same multiplication surjectivity holds for the complete target unit space. -/
theorem target_unit_eq_prod (hb : Sincere β) (hC : determinantPolynomial τ ≠ 0)
    (ht : Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A) =
      semiInvariants ℂ β (eulerWeightLeft α)) :
    semiInvariants ℂ β (eulerWeightLeft α) =
      ∏ i, semiInvariants ℂ β (F.targetWeight i) := by
  apply le_antisymm
  · rw [← ht, ← targetEvaluationSpan_determinantPolynomial]
    have he : Associated (MvPolynomial.rename Sum.swap (determinantPolynomial τ))
        (∏ i, MvPolynomial.rename Sum.swap (F.factor i)) := by
      simpa only [map_prod] using F.factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)
    exact MvPolynomial.sourceEvaluationSpan_le_prod_of_associated_prod _
      (fun i ↦ MvPolynomial.rename Sum.swap (F.factor i)) _ he
      fun i y ↦ specializeRight_mem_semiInvariants_of_generic (F.target_character i) y
  · rw [← F.targetWeight_sum hb hC]
    exact prod_semiInvariants_le F.targetWeight

/-- Supported left-weight effectivity realizes each target character. -/
theorem exists_groupSource {height : Q → ℕ} (hQ : IsAcyclicBy height) (hb : Sincere β)
    (hLE : Reduction.LeftWeightEffectivityInput (TargetFunctionField α) β) :
    ∃ a : Fin F.count → Q → ℕ,
      (∀ i, F.targetWeight i = eulerWeightLeft (a i)) ∧ ∀ i, a i ≠ 0 := by
  classical
  have hex (i : Fin F.count) : ∃ a : Q → ℕ, F.targetWeight i = eulerWeightLeft a := by
    have hne : semiInvariants (TargetFunctionField α) β (F.targetWeight i) ≠ ⊥ := by
      intro hz
      have hm := F.target_character i
      rw [hz, Submodule.mem_bot] at hm
      apply (F.flip_generic_irreducible i).ne_zero
      simpa only [genericRight_eq_atGenericTarget] using hm
    obtain ⟨a, hw⟩ := hLE _ hne
    refine ⟨a, funext fun v ↦ ?_⟩
    exact (hw v (Nat.ne_of_gt (hb v))).symm.trans
      (Reduction.coordLeftEulerWeight_eq_eulerForm a v)
  choose a ha using hex
  refine ⟨a, ha, fun i hz ↦ ?_⟩
  have hm := F.target_character i
  have hzero : eulerWeightLeft (0 : Q → ℕ) = 0 := by
    ext v
    simp [eulerWeightLeft, eulerForm]
  rw [ha i, hz, hzero] at hm
  exact not_irreducible_of_mem_zero_weight hQ hm
    (by simpa only [genericRight_eq_atGenericTarget] using F.flip_generic_irreducible i)

end CharacterPrimeFactorization

section LeftEulerInjectivity

/-- Arrow reversal reduces left Euler injectivity to the existing right Euler theorem. -/
theorem eulerWeightLeft_injective_of_acyclic {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    Function.Injective (eulerWeightLeft (Q := Q)) := by
  classical
  have hopp : IsAcyclicBy (fun i : Qᵒᵖ ↦ (Finset.univ.sup height) - height i.unop) := by
    intro i j hf
    obtain ⟨f⟩ := hf
    have hij := hQ j.unop i.unop ⟨f.unop⟩
    have hi : height i.unop ≤ Finset.univ.sup height := Finset.le_sup (Finset.mem_univ _)
    lia
  intro a b hab
  have he : eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) =
      eulerWeightRight (fun i : Qᵒᵖ ↦ b i.unop) := by
    ext i
    rw [Reduction.eulerWeightRight_op a i.unop, Reduction.eulerWeightRight_op b i.unop]
    rw [Reduction.coordLeftEulerWeight_eq_eulerForm a i.unop,
      Reduction.coordLeftEulerWeight_eq_eulerForm b i.unop]
    exact congrArg Neg.neg (congrFun hab i.unop)
  have heq := Reduction.eulerWeightRight_injective_of_acyclic hopp he
  exact funext fun i ↦ congrFun heq (Opposite.op i)

/-- Left Euler weights commute with finite sums of dimension vectors. -/
theorem eulerWeightLeft_sum {I : Type*} (J : Finset I) (a : I → Q → ℕ) :
    eulerWeightLeft (∑ i ∈ J, a i) = ∑ i ∈ J, eulerWeightLeft (a i) := by
  classical
  have hw (b : Q → ℕ) : eulerWeightLeft b = Reduction.coordLeftEulerWeight b := by
    ext v
    exact (Reduction.coordLeftEulerWeight_eq_eulerForm b v).symm
  simp_rw [hw]
  ext v
  simp only [Reduction.coordLeftEulerWeight, Finset.sum_apply, Nat.cast_sum,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Target-weight additivity gives the source dimension sum. -/
theorem CharacterPrimeFactorization.groupSource_sum {τ : AIdx α β ≃ VIdx α β}
    (F : CharacterPrimeFactorization τ) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hb : Sincere β) (hC : determinantPolynomial τ ≠ 0) (a : Fin F.count → Q → ℕ)
    (ha : ∀ i, F.targetWeight i = eulerWeightLeft (a i)) : ∑ i, a i = α := by
  apply eulerWeightLeft_injective_of_acyclic hQ
  rw [eulerWeightLeft_sum Finset.univ, ← F.targetWeight_sum hb hC]
  exact Finset.sum_congr rfl fun i _ ↦ (ha i).symm

end LeftEulerInjectivity

end FixedQuiver

/-- The DW spanning facts used by factor extraction, separately on the two fields
and orientations. This proposition is an external input, not an assumption or instance.
Reference: DW, arXiv:math/0608288v2, Theorem 2.3, the opposite-quiver transport,
and scalar extension to the rational function fields of the representation spaces.
The first two equalities retain the prescribed dimensions on the sincere support. -/
def FactorDeterminantalSpanningInput : Prop :=
  ∀ p : Pair, p.IsReduced → ∀ τ : AIdx p.source p.target ≃ VIdx p.source p.target,
    (Submodule.span ℂ (Set.range fun B : CoordRep ℂ p.quiver.Vertex p.target ↦
      schofieldPolyLeft τ B) = semiInvariants ℂ p.source (eulerWeightRight p.target)) ∧
    (Submodule.span ℂ (Set.range fun A : CoordRep ℂ p.quiver.Vertex p.source ↦
      targetDeterminant τ A) = semiInvariants ℂ p.target (eulerWeightLeft p.source)) ∧
    DeterminantalSpanning (TargetFunctionField p.target) p.source ∧
    Reduction.LeftWeightEffectivityInput (TargetFunctionField p.source) p.target

/-- The proved first layer: mixed primes, two Euler dimension decompositions, and
full target-unit spanning. The two remaining rank conclusions are deliberately absent. -/
structure FactorEulerDecompositionData (p : Pair) where
  indexing : AIdx p.source p.target ≃ VIdx p.source p.target
  primes : CharacterPrimeFactorization indexing
  groupSource : Fin primes.count → p.quiver.Vertex → ℕ
  groupTarget : Fin primes.count → p.quiver.Vertex → ℕ
  source_sum : ∀ v, ∑ g, groupSource g v = p.source v
  target_sum : ∀ v, ∑ g, groupTarget g v = p.target v
  source_nonzero : ∀ g, groupSource g ≠ 0
  target_nonzero : ∀ g, groupTarget g ≠ 0
  sourceWeight : ∀ g, primes.sourceWeight g = eulerWeightRight (groupTarget g)
  targetWeight : ∀ g, primes.targetWeight g = eulerWeightLeft (groupSource g)
  full_unit : Submodule.span ℂ (Set.range
      fun A : CoordRep ℂ p.quiver.Vertex p.source ↦ targetDeterminant indexing A) =
    semiInvariants ℂ p.target (eulerWeightLeft p.source)

/-- All first-layer fields follow from the bilateral affine reduced-pair conditions
and the explicitly named DW input. Stability and primitivity are not needed in this step. -/
theorem exists_factorEulerDecomposition (hDS : FactorDeterminantalSpanningInput)
    (p : Pair) (hp : p.IsReduced) : Nonempty (FactorEulerDecompositionData p) := by
  let τ := positivePairIndexing hp.1.1
  obtain ⟨hs, ht, hDSs, hLEt⟩ := hDS p hp τ
  obtain ⟨F⟩ := exists_characterPrimeFactorization τ hp.1.1 hp.2.2.2.2.2.1
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hs ht
  have hQ : IsAcyclicBy p.quiver.height := p.quiver.increasing
  have hC := determinantPolynomial_ne_zero_of_positive τ hp.1.1
  obtain ⟨b, hb, hb0⟩ := F.exists_groupTarget hQ hp.2.1 hDSs
  obtain ⟨a, ha, ha0⟩ := F.exists_groupSource hQ hp.2.2.1 hLEt
  refine ⟨{
    indexing := τ
    primes := F
    groupSource := a
    groupTarget := b
    source_sum := ?_
    target_sum := ?_
    source_nonzero := ha0
    target_nonzero := hb0
    sourceWeight := hb
    targetWeight := ha
    full_unit := ht }⟩
  · intro v
    simpa only [Finset.sum_apply] using congrFun (F.groupSource_sum hQ hp.2.2.1 hC a ha) v
  · intro v
    simpa only [Finset.sum_apply] using congrFun (F.groupTarget_sum hQ hp.2.1 hC b hb) v

/-- The cross-circle comparison and split-target separation.
See `factorSplitRankInput_of_globalSpanning`. -/
def FactorSplitRankInput : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ F : FactorEulerDecompositionData p,
    (∀ g h, g ≠ h → circ ℂ (F.groupSource g) (F.groupTarget h) = 1) ∧
    (∀ g (s : MvPolynomial (RepVar p.target) ℂ),
      s ∈ semiInvariants ℂ p.target (eulerWeightLeft (F.groupSource g)) →
      (∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (F.groupTarget h),
        MvPolynomial.eval (arrowCoords p.target p.target ℂ
          ((funext F.target_sum) ▸ coordinateDirectSum F.groupTarget B)) s = 0) → s = 0)

/-- Spanning and the split rank calculation give the factor groups. -/
theorem factorGroupDecomposition_of_spanning_and_splitRank
    (hDS : FactorDeterminantalSpanningInput) (hRank : FactorSplitRankInput) :
    FactorGroupDecompositionInput := by
  intro p hp _
  obtain ⟨F⟩ := exists_factorEulerDecomposition hDS p hp
  obtain ⟨hcross, hsep⟩ := hRank p hp F
  refine ⟨{
    groupCount := F.primes.count
    groupSource := F.groupSource
    groupTarget := F.groupTarget
    source_sum := F.source_sum
    target_sum := F.target_sum
    source_nonzero := F.source_nonzero
    target_nonzero := F.target_nonzero
    cross_circ_one := hcross
    indexing := F.indexing
    polynomial := F.primes.factor
    irreducible := F.primes.irreducible
    distinct := F.primes.distinct
    factorization := F.primes.factorization
    source_character := ?_
    target_character := ?_
    full_unit := F.full_unit
    split_evaluation_separates := hsep }⟩
  · intro g
    rw [← F.sourceWeight g]
    exact F.primes.source_character g
  · intro g
    rw [← F.targetWeight g]
    exact F.primes.target_character g

end StretchedLRFiniteness.Skeleton
