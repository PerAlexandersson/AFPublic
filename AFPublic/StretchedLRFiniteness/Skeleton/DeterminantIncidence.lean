/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.IncidenceFiber
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentCoprime
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.CoreLemma1
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SourceScaling
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import AFPublic.Shared.FieldTheory.Galois.SquarefreePolynomial
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import Mathlib.Tactic

/-! # Two Schofield determinant equations over the same target -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

private theorem geometric_squarefree (τ : AIdx a b ≃ VIdx a b)
    (hp : IsPositivePair a b) (hs : unitSquarefree a b) :
    Squarefree (atGeometricGenericTarget (determinantPolynomial τ)) := by
  have hn : atGeometricGenericTarget (determinantPolynomial τ) ≠ 0 := by
    intro he
    apply determinantPolynomial_ne_zero_of_positive τ hp
    apply atGenericTarget_injective
    apply map_injective _ (algebraMap (TargetFunctionField b) (TargetAlgebraicClosure b)).injective
    simpa only [atGeometricGenericTarget, atGenericTarget, map_zero] using he
  rw [atGeometricGenericTarget_eq_eval₂] at hn ⊢
  apply squarefree_eval₂_of_squarefree_specializations _ _ _ hn
  intro y hy
  let B : CoordRep ℂ Q.Vertex b := (arrowCoords b b ℂ).symm y
  have he : arrowCoords b b ℂ B = y := LinearEquiv.apply_symm_apply _ y
  change specializeRight y (determinantPolynomial τ) ≠ 0 at hy
  change Squarefree (specializeRight y (determinantPolynomial τ))
  rw [← he, specializeRight_determinantPolynomial] at hy ⊢
  exact hs _ (schofieldPolyLeft_mem_semiInvariants τ B) hy

/-- Sincerity and primitive target dimension force the rational generic
determinant to be a nonunit. -/
private theorem not_isUnit_generic (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b) :
    ¬ IsUnit (genericRight (determinantPolynomial τ)) := by
  rw [genericRight_eq_atGenericTarget]
  intro hu
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hw := eq_zero_of_C_mem_semiInvariants (isUnit_iff_ne_zero.mp hc)
    (he ▸ generic_determinant_mem_semiInvariants τ) ha
  have h := hb.2 2 (exists_nsmul_of_eulerWeightRight_eq_nsmul Q.increasing b 0 2
    (by rw [hw, smul_zero]))
  contradiction

/-- Geometric factors form one Galois orbit and have the same weight.
Primitivity in the Euler lattice then forces the orbit size to be one. -/
theorem geometric_determinant_irreducible (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ)) :
    Irreducible (atGeometricGenericTarget (determinantPolynomial τ)) := by
  classical
  let K := TargetAlgebraicClosure b
  let P := determinantPolynomial τ
  have hi : Irreducible (atGenericTarget P) := by
    rw [← genericRight_eq_atGenericTarget]
    exact irreducible_genericRight hirr (not_isUnit_generic τ ha hb)
  have hn : atGeometricGenericTarget P ≠ 0 := by
    intro hz
    exact hi.ne_zero (map_injective _ (algebraMap (TargetFunctionField b) K).injective
      (hz.trans (map_zero _).symm))
  have hs : atGeometricGenericTarget P ∈ semiInvariants K a (eulerWeightRight b) :=
    Spanning.map_mem_semiInvariants (generic_determinant_mem_semiInvariants τ)
  obtain ⟨labels⟩ := exists_geometricFactorLabels P hn
    (squarefree_map_of_irreducible_of_isGalois hi)
  have hpos : 0 < labels.count := by
    by_contra! hz
    have hu : IsUnit (atGeometricGenericTarget P) :=
      labels.complete.isUnit_iff.mpr (by simp [Nat.eq_zero_of_le_zero hz])
    exact not_isUnit_map_of_irreducible _ (algebraMap (TargetFunctionField b) K).injective hi hu
  have hdvd (i : Fin labels.count) : labels.factor i ∣ atGeometricGenericTarget P :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans labels.complete.symm.dvd
  let i₀ : Fin labels.count := ⟨0, hpos⟩
  obtain ⟨χ, hχ⟩ := exists_weight_of_irreducible_dvd hs hn
    (labels.irreducible i₀) (hdvd i₀)
  let _ : MulAction.IsPretransitive (K ≃ₐ[TargetFunctionField b] K) labels.Label :=
    labels.isPretransitive_galoisAction hi
  have hall (i : Fin labels.count) : labels.factor i ∈ semiInvariants K a χ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (K ≃ₐ[TargetFunctionField b] K) (⟨i₀⟩ : labels.Label) (⟨i⟩ : labels.Label)
    have hc := (hasPolynomialCharacter_of_mem_semiInvariants (algebraMap ℂ K) hχ).map g.toRingHom
    have hbase : g.toRingHom.comp (algebraMap ℂ K) = algebraMap ℂ K := by
      ext c
      exact g.commutes (algebraMap ℂ (TargetFunctionField b) c)
    rw [hbase] at hc
    have he := labels.smul_factor g (⟨i₀⟩ : labels.Label)
    rw [hg] at he
    exact mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ K) hs hn (hdvd i)
      (hasPolynomialCharacter_of_associated he hc)
  have hw : labels.count • χ = eulerWeightRight b := by
    have ht := sum_weights_eq_of_associated_prod ha hs hn labels.factor (fun _ => χ)
      hall labels.complete
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using ht
  have hu := hb.2 labels.count
    (exists_nsmul_of_eulerWeightRight_eq_nsmul Q.increasing b χ _ hw.symm)
  let _ : Unique (Fin labels.count) := ⟨⟨i₀⟩, fun i => by
    apply Fin.ext
    dsimp [i₀]
    lia⟩
  apply labels.complete.irreducible_iff.mpr
  simpa only [Fintype.prod_unique] using labels.irreducible (default : Fin labels.count)

/-- The target coordinate ring on the principal open selected by a source. -/
abbrev DeterminantChart (τ : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q.Vertex a) :=
  Localization.Away (targetDeterminant τ A)

/-- Write the determinant as a polynomial in the source over the target ring. -/
@[expose] def sourceEquation (τ : AIdx a b ≃ VIdx a b) :
    MvPolynomial (RepVar a) (MvPolynomial (RepVar b) ℂ) :=
  sumAlgEquiv ℂ (RepVar a) (RepVar b) (determinantPolynomial τ)

/-- Evaluating the source equation gives the polynomial inverted on the chart. -/
theorem eval_sourceEquation (τ : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q.Vertex a) :
    eval (C ∘ arrowCoords a a ℂ A) (sourceEquation τ) = targetDeterminant τ A := by
  let x := arrowCoords a a ℂ A
  have he : (eval (C ∘ x)).comp (sumAlgEquiv ℂ (RepVar a) (RepVar b)).toRingHom =
      (specializeRight x).comp (rename Sum.swap).toRingHom := by
    apply ringHom_ext
    · intro t
      simp [specializeRight]
    · rintro (i | j) <;> simp [specializeRight]
  exact (DFunLike.congr_fun he (determinantPolynomial τ)).trans
    (specializeRight_flip_determinantPolynomial τ A)

/-- The simultaneous incidence ideal in two independent source blocks,
over the localization of the common target ring. -/
@[expose] def determinantIncidence (τ : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q.Vertex a) :
    Ideal (MvPolynomial (RepVar a ⊕ RepVar a) (DeterminantChart τ A)) :=
  let F := map (algebraMap (MvPolynomial (RepVar b) ℂ) (DeterminantChart τ A))
    (sourceEquation τ)
  incidenceIdeal F F

/-- On every nonempty determinant chart of a reduced pair the two equations
cut out a reduced ring. This includes reducible joint determinants. -/
theorem determinantIncidence_isRadical (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (A : CoordRep ℂ Q.Vertex a)
    (hA : targetDeterminant τ A ≠ 0) :
    (determinantIncidence τ A).IsRadical := by
  have hsq := geometric_squarefree τ hp.1.1 hp.2.2.2.2.2.2.1
  unfold atGeometricGenericTarget at hsq
  rw [← genericRight_eq_atGenericTarget] at hsq
  exact incidenceIdeal_away_isRadical (S := DeterminantChart τ A)
    (K := TargetFunctionField b) (L := TargetAlgebraicClosure b)
    (sourceEquation τ) _ _ hA (eval_sourceEquation τ A) hsq

/-- Joint irreducibility makes every nonempty chart integral. -/
theorem determinantIncidence_isPrime (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (hirr : Irreducible (determinantPolynomial τ))
    (A : CoordRep ℂ Q.Vertex a) (hA : targetDeterminant τ A ≠ 0) :
    (determinantIncidence τ A).IsPrime := by
  have hi := geometric_determinant_irreducible τ hp.2.1 hp.2.2.2.2.1 hirr
  unfold atGeometricGenericTarget at hi
  rw [← genericRight_eq_atGenericTarget] at hi
  exact incidenceIdeal_away_isPrime (S := DeterminantChart τ A)
    (K := TargetFunctionField b) (L := TargetAlgebraicClosure b)
    (sourceEquation τ) _ _ hA (eval_sourceEquation τ A) hi

/-- At coefficient three the rank obstruction supplies joint irreducibility. -/
theorem exists_prime_determinant_charts (p : Pair) (hp : p.IsReduced) (hk : p.coeff = 3) :
    ∃ τ : AIdx p.source p.target ≃ VIdx p.source p.target,
      (∃ A, targetDeterminant τ A ≠ 0) ∧
        ∀ A, targetDeterminant τ A ≠ 0 → (determinantIncidence τ A).IsPrime := by
  obtain ⟨τ, hi⟩ := detIrreducible_of_reduced_small_coefficient p hp hk.le
  exact ⟨τ, exists_nonzero_targetDeterminant τ hp.1.1, determinantIncidence_isPrime τ hp hi⟩

private def geometricTarget (b : Q.Vertex → ℕ) :
    CoordRep (TargetAlgebraicClosure b) Q.Vertex b :=
  (arrowCoords b b _).symm fun i => algebraMap (TargetFunctionField b) _
    (algebraMap (MvPolynomial (RepVar b) ℂ) _ (X i))

private theorem geometric_eq_schofield (τ : AIdx a b ≃ VIdx a b) :
    atGeometricGenericTarget (determinantPolynomial τ) =
      schofieldPolyLeft τ (geometricTarget b) := by
  rw [atGeometricGenericTarget_eq_eval₂]
  unfold determinantPolynomial schofieldPolyLeft
  rw [eval₂Hom_map_hom]
  have hc : (algebraMap ℂ (MvPolynomial (RepVar a) (TargetAlgebraicClosure b))).comp
      (Int.castRingHom ℂ) = Int.castRingHom _ := by ext; simp
  rw [hc]
  simp [geometricTarget]

/-- Geometric squarefreeness at the generic target persists under every
positive source scaling. Only the original pair must be reduced. -/
theorem geometric_determinant_squarefree_nsmul (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    Squarefree (atGeometricGenericTarget (determinantPolynomial τm)) := by
  have hs := geometric_squarefree τ hp.1.1 hp.2.2.2.2.2.2.1
  rw [geometric_eq_schofield] at hs ⊢
  exact squarefree_schofieldPolyLeft_nsmul Q.increasing hp.2.1 _ τ hs m hm τm

/-- Joint irreducibility at scale one gives geometric generic irreducibility
at all positive scales, for any choice of determinant indexing. -/
theorem geometric_determinant_irreducible_nsmul (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    Irreducible (atGeometricGenericTarget (determinantPolynomial τm)) := by
  have hi := geometric_determinant_irreducible τ ha hb hirr
  rw [geometric_eq_schofield] at hi ⊢
  exact irreducible_schofieldPolyLeft_nsmul Q.increasing ha _ τ hi m hm τm

/-- The nonempty determinant charts remain reduced at every positive scale. -/
theorem determinantIncidence_isRadical_nsmul (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) (A : CoordRep ℂ Q.Vertex (m • a))
    (hA : targetDeterminant τm A ≠ 0) : (determinantIncidence τm A).IsRadical := by
  have hs := geometric_determinant_squarefree_nsmul τ hp m hm τm
  unfold atGeometricGenericTarget at hs
  rw [← genericRight_eq_atGenericTarget] at hs
  exact incidenceIdeal_away_isRadical (S := DeterminantChart τm A)
    (K := TargetFunctionField b) (L := TargetAlgebraicClosure b)
    (sourceEquation τm) _ _ hA (eval_sourceEquation τm A) hs

/-- On the irreducible branch all nonempty scaled charts are integral. -/
theorem determinantIncidence_isPrime_nsmul (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (A : CoordRep ℂ Q.Vertex (m • a)) (hA : targetDeterminant τm A ≠ 0) :
    (determinantIncidence τm A).IsPrime := by
  have hi := geometric_determinant_irreducible_nsmul τ ha hb hirr m hm τm
  unfold atGeometricGenericTarget at hi
  rw [← genericRight_eq_atGenericTarget] at hi
  exact incidenceIdeal_away_isPrime (S := DeterminantChart τm A)
    (K := TargetFunctionField b) (L := TargetAlgebraicClosure b)
    (sourceEquation τm) _ _ hA (eval_sourceEquation τm A) hi

theorem exists_chart_of_geometric_ne_zero (τ : AIdx a b ≃ VIdx a b)
    (h : atGeometricGenericTarget (determinantPolynomial τ) ≠ 0) :
    ∃ A, targetDeterminant τ A ≠ 0 := by
  by_contra! hz
  have he : determinantPolynomial τ = 0 := by
    apply MvPolynomial.funext
    intro x
    let A : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm (x ∘ Sum.inl)
    have hx : arrowCoords a a ℂ A = x ∘ Sum.inl := LinearEquiv.apply_symm_apply _ _
    have ht := hz A
    rw [← specializeRight_flip_determinantPolynomial, hx] at ht
    have hh := congrArg (eval (x ∘ Sum.inr)) ht
    rw [eval_specializeRight, eval_rename] at hh
    have heq : Sum.elim (x ∘ Sum.inr) (x ∘ Sum.inl) ∘ Sum.swap = x := by
      funext i
      cases i <;> rfl
    rwa [heq, map_zero, ← map_zero (eval x)] at hh
  exact h (by simp [he, atGeometricGenericTarget, atGenericTarget])

/-- At coefficient three there are integral charts at every positive scale. -/
theorem exists_prime_determinant_charts_nsmul (p : Pair) (hp : p.IsReduced)
    (hk : p.coeff = 3) (m : ℕ) (hm : 0 < m) :
    ∃ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
      (∃ A, targetDeterminant τ A ≠ 0) ∧
        ∀ A, targetDeterminant τ A ≠ 0 → (determinantIncidence τ A).IsPrime := by
  obtain ⟨τ, hi⟩ := detIrreducible_of_reduced_small_coefficient p hp hk.le
  obtain ⟨τm⟩ := Reduction.exists_schofieldIndex_nsmul hp.1.1.1 m
  exact ⟨τm, exists_chart_of_geometric_ne_zero τm
    (geometric_determinant_irreducible_nsmul τ hp.2.1 hp.2.2.2.2.1 hi m hm τm).ne_zero,
    determinantIncidence_isPrime_nsmul τ hp.2.1 hp.2.2.2.2.1 hi m hm τm⟩

/-- For a positive pair with sincere source, gcd one of the source space
persists along the source ray. We need spanning only at scale one. -/
theorem unitGcdOne_nsmul (hp : IsPositivePair a b) (ha : Sincere a)
    (hg : unitGcdOne a b) (m : ℕ) (hm : 0 < m) : unitGcdOne (m • a) b := by
  let τ := positivePairIndexing hp
  obtain ⟨τm⟩ := Reduction.exists_schofieldIndex_nsmul hp.1 m
  have hn : ∃ B : CoordRep ℂ Q.Vertex b, schofieldPolyLeft τ B ≠ 0 := by
    obtain ⟨A, B, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq a b ℂ
    have hd := (schofieldDet_ne_zero_iff τ A B).mpr
      (Submodule.finrank_eq_zero.mp (hA.trans hp.2))
    refine ⟨B, fun hz => hd ?_⟩
    rw [← eval_schofieldPolyLeft, hz, map_zero]
  have hs := Reduction.source_span_of_sincere_acyclic Q.increasing (fun i => (ha i).ne')
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) a Q.increasing) τ
  intro g hgu
  by_contra! h
  apply hgu.not_isUnit
  apply isUnit_of_dvd_all_schofieldPolyLeft_nsmul Q.increasing ha τ hn _ m hm τm g
    (fun B => h _ (schofieldPolyLeft_mem_semiInvariants τm B))
  intro f hf
  obtain ⟨s, hs', hfs⟩ := hg f hf
  rw [hs] at hs'
  by_contra! he
  exact hfs (dvd_of_mem_span_of_dvd f _ he hs')

/-- Multiplication of the source dimension scales the target weight.
Powers of the original sections already exclude any fixed divisor. -/
theorem targetGcdOne_nsmul (hg : characterGcdOne b (eulerWeightLeft a)) (m : ℕ) :
    characterGcdOne b (eulerWeightLeft (m • a)) := by
  intro f hf
  obtain ⟨s, hs, hfs⟩ := hg f hf
  refine ⟨s ^ m, ?_, fun h => hfs (hf.prime.dvd_of_dvd_pow h)⟩
  rw [eulerWeightLeft_eq_coordLeftEulerWeight, Reduction.coordLeftEulerWeight_nsmul]
  exact pow_mem_semiInvariants hs m

/-- Both complete systems of a reduced pair have gcd one at all positive
source scales, including when the joint determinant is reducible. -/
theorem scaled_gcdOne (p : Pair) (hp : p.IsReduced) (m : ℕ) (hm : 0 < m) :
    unitGcdOne (m • p.source) p.target ∧
      characterGcdOne p.target (eulerWeightLeft (m • p.source)) :=
  ⟨unitGcdOne_nsmul hp.1.1 hp.2.1 hp.2.2.2.2.2.1 m hm,
    targetGcdOne_nsmul hp.2.2.2.2.2.2.2.1 m⟩

/-- The target determinants span the entire left Euler weight space. -/
theorem complete_target_span (τ : AIdx a b ≃ VIdx a b) :
    Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q.Vertex a => targetDeterminant τ A) =
      semiInvariants ℂ b (eulerWeightLeft a) := by
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨_, ht⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDW Q
  rw [eulerWeightLeft_eq_coordLeftEulerWeight]
  exact (ht a b τ).symm

/-- A fixed target prime divides the joint determinant. It becomes a unit over
the target field, whereas the irreducible determinant remains a nonunit. -/
theorem targetGcdOne_of_irreducible (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b)
    (hi : Irreducible (determinantPolynomial τ)) :
    characterGcdOne b (eulerWeightLeft a) := by
  intro f hf
  by_contra! h
  have hd : rename Sum.inr f ∣ determinantPolynomial τ := by
    apply MvPolynomial.dvd_of_forall_eval_eq_zero
      (irreducible_rename_of_injective _ Sum.inr_injective hf)
    intro x hx
    rw [eval_rename] at hx
    let A : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm (x ∘ Sum.inl)
    have hA : arrowCoords a a ℂ A = x ∘ Sum.inl := LinearEquiv.apply_symm_apply _ _
    have ht : f ∣ targetDeterminant τ A := h _ (by
      rw [← complete_target_span τ]
      exact Submodule.subset_span ⟨A, rfl⟩)
    rw [← specializeRight_flip_determinantPolynomial, hA] at ht
    have hz := map_dvd (eval (x ∘ Sum.inr)) ht
    rw [hx, zero_dvd_iff, eval_specializeRight, eval_rename] at hz
    have he : Sum.elim (x ∘ Sum.inr) (x ∘ Sum.inl) ∘ Sum.swap = x := by
      funext i
      cases i <;> rfl
    rwa [he] at hz
  obtain ⟨g, hg⟩ := hd
  have hu := (hi.isUnit_or_isUnit hg).resolve_left
    (irreducible_rename_of_injective _ Sum.inr_injective hf).not_isUnit
  apply not_isUnit_generic τ ha hb
  rw [hg, map_mul, genericRight_rename_inr]
  exact (((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf.ne_zero).isUnit.map C).mul
    (hu.map genericRight)

/-- Two independent source blocks give relatively prime equations in the
joint ring, before passage to any fraction field. -/
theorem sourceEquation_isRelPrime (τ : AIdx a b ≃ VIdx a b)
    (hn : ∃ A, targetDeterminant τ A ≠ 0) (hg : characterGcdOne b (eulerWeightLeft a)) :
    IsRelPrime (rename Sum.inl (sourceEquation τ)) (rename Sum.inr (sourceEquation τ)) := by
  obtain ⟨A, hA⟩ := hn
  have he : sourceEquation τ ≠ 0 := by
    intro hz
    exact hA (by rw [← eval_sourceEquation, hz, map_zero])
  apply isRelPrime_independent_of_primitive _ _ he he
  intro c hc
  have hd (U : CoordRep ℂ Q.Vertex a) : c ∣ targetDeterminant τ U := by
    rw [← eval_sourceEquation]
    simpa only [eval_C] using map_dvd (eval (C ∘ arrowCoords a a ℂ U)) hc
  by_contra hu
  obtain ⟨f, hf, hfc⟩ := WfDvdMonoid.exists_irreducible_factor hu
    (ne_zero_of_dvd_ne_zero hA (hd A))
  obtain ⟨s, hs, hfs⟩ := hg f hf
  rw [← complete_target_span τ] at hs
  exact hfs (hfc.trans (dvd_of_mem_span_of_dvd c _ hd hs))

private def geometricMap (a b : Q.Vertex → ℕ) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℂ →+*
      MvPolynomial (RepVar a) (TargetAlgebraicClosure b) :=
  (map (algebraMap (TargetFunctionField b) (TargetAlgebraicClosure b))).comp genericRight

private theorem geometricMap_apply (P : MvPolynomial (RepVar a ⊕ RepVar b) ℂ) :
    geometricMap a b P = atGeometricGenericTarget P := by
  simp only [geometricMap, RingHom.comp_apply, genericRight_eq_atGenericTarget,
    atGeometricGenericTarget]

private theorem geometricMap_reflects_units (τ : AIdx a b ≃ VIdx a b)
    (hg : characterGcdOne b (eulerWeightLeft a))
    {f : MvPolynomial (RepVar a ⊕ RepVar b) ℂ} (hd : f ∣ determinantPolynomial τ)
    (hu : IsUnit (geometricMap a b f)) : IsUnit f := by
  by_contra hnu
  have hn : f ≠ 0 := fun h => hu.ne_zero (by rw [h, map_zero])
  obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hn
  have hi := irreducible_genericRight hp
    (not_isUnit_genericRight_of_gcdOne_flip hp (hpf.trans hd)
      (target_evaluation_gcdOne_of_span τ (complete_target_span τ) hg))
  let ι := algebraMap (TargetFunctionField b) (TargetAlgebraicClosure b)
  exact not_isUnit_map_of_irreducible ι ι.injective hi
    (isUnit_of_dvd_unit (map_dvd (geometricMap a b) hpf) hu)

/-- Gcd one excludes pure target factors. Thus the geometric squarefreeness
already proved along the ray descends to the full joint polynomial. -/
theorem determinantPolynomial_squarefree_nsmul (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    Squarefree (determinantPolynomial τm) := by
  have hs := geometric_determinant_squarefree_nsmul τ hp m hm τm
  rw [← geometricMap_apply] at hs
  intro f hf
  apply geometricMap_reflects_units τm (targetGcdOne_nsmul hp.2.2.2.2.2.2.2.1 m)
    ((dvd_mul_right f f).trans hf)
  apply hs
  rw [← map_mul]
  exact map_dvd _ hf

/-- Joint irreducibility at scale one persists at every positive source scale. -/
theorem determinantPolynomial_irreducible_nsmul (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    Irreducible (determinantPolynomial τm) := by
  have hi := geometric_determinant_irreducible_nsmul τ hp.2.1 hp.2.2.2.2.1 hirr m hm τm
  rw [← geometricMap_apply] at hi
  let φ := geometricMap (m • a) b
  have hg := targetGcdOne_nsmul hp.2.2.2.2.2.2.2.1 m
  refine ⟨fun h => hi.not_isUnit (h.map φ), ?_⟩
  intro f g hfg
  rcases hi.isUnit_or_isUnit ((congrArg φ hfg).trans (map_mul φ f g)) with h | h
  · exact Or.inl (geometricMap_reflects_units τm hg (hfg ▸ dvd_mul_right _ _) h)
  · exact Or.inr (geometricMap_reflects_units τm hg (hfg ▸ dvd_mul_left _ _) h)

/-- The coprimality input for the raw matrix boundary complex at every
positive source scale, with no irreducibility assumption. -/
theorem sourceEquation_isRelPrime_nsmul (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    IsRelPrime (rename Sum.inl (sourceEquation τm)) (rename Sum.inr (sourceEquation τm)) :=
  sourceEquation_isRelPrime τm (exists_chart_of_geometric_ne_zero τm
    (geometric_determinant_squarefree_nsmul τ hp m hm τm).ne_zero)
    (targetGcdOne_nsmul hp.2.2.2.2.2.2.2.1 m)

end StretchedLRFiniteness.Skeleton
