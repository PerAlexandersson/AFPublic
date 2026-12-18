/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.FactorSplitSpans
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Split evaluation spans for factor groups

## Main declarations

* `FactorEulerDecompositionData.groupTarget_indexing`: each target group is Euler-balanced.
* `FactorEulerDecompositionData.split_source_span`, `split_target_span`: the two split spans.
* `FactorEulerDecompositionData.associated_factor_splitSource`,
  `associated_factor_splitTarget`: projective factor identification.
* `FactorEulerDecompositionData.cross_circ_eq_one`: the off-diagonal rank-one comparison.
* `factorSplitRankInput_of_globalSpanning`: the complete rank input from global DW spanning.
* `factorGroupDecomposition_of_globalDeterminantalSpanning`: factor-group construction
  with only the explicitly named global DW spanning input.

Source: companion `factors-proposition-1`; DW Theorem 2.3. The acyclic stabilization
API supplies the fixed-dimension spans from global DS, on both orientations.
The frozen `FactorDeterminantalSpanningInput` is weaker than global DS; its exact
scope is preserved. The final one-input endpoint uses the separately named
`GlobalFactorDeterminantalSpanningInput`, without assuming a bridge in the other direction.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace FactorEulerDecompositionData

variable {p : Pair} (F : FactorEulerDecompositionData p)

/-- The actual target representation corresponding to a tuple of group representations. -/
def splitTarget {K : Type} [Field K]
    (B : ∀ g, CoordRep K p.quiver.Vertex (F.groupTarget g)) :
    CoordRep K p.quiver.Vertex p.target :=
  (funext F.target_sum) ▸ coordinateDirectSum F.groupTarget B

/-- The nonzero generic source factor has total weight zero. -/
theorem groupTarget_euler_zero (g : Fin F.primes.count) :
    eulerForm p.quiver.Vertex (fun v ↦ (p.source v : ℤ))
      (fun v ↦ (F.groupTarget g v : ℤ)) = 0 := by
  let s := atGenericTarget (F.primes.factor g)
  have hs : s ∈ semiInvariants (TargetFunctionField p.target) p.source
      (eulerWeightRight (F.groupTarget g)) := by
    rw [← F.sourceWeight g]
    exact F.primes.source_character g
  have hs0 : s ≠ 0 := by
    simpa only [s, genericRight_eq_atGenericTarget] using (F.primes.generic_irreducible g).ne_zero
  have hex : ∃ x : RepVar p.source → TargetFunctionField p.target,
      MvPolynomial.eval x s ≠ 0 := by
    by_contra! hx
    apply hs0
    apply MvPolynomial.funext
    intro x
    simpa using hx x
  obtain ⟨x, hx⟩ := hex
  let A : CoordRep (TargetFunctionField p.target) p.quiver.Vertex p.source :=
    (arrowCoords p.source p.source _).symm x
  have he : arrowCoords p.source p.source _ A = x := LinearEquiv.apply_symm_apply _ x
  have hw := weight_eq_zero_of_eval_ne_zero hs A (by simpa only [he] using hx)
  rw [weight_eulerWeightRight] at hw
  exact neg_eq_zero.mp hw

/-- Group target dimensions supply square determinant indices. -/
def groupTarget_indexing (g : Fin F.primes.count) :
    AIdx p.source (F.groupTarget g) ≃ VIdx p.source (F.groupTarget g) :=
  Reduction.schofieldIndexOfEulerZero _ _ (F.groupTarget_euler_zero g)

/-- The nonzero generic target factor also has total weight zero. -/
theorem groupSource_euler_zero (g : Fin F.primes.count) :
    eulerForm p.quiver.Vertex (fun v ↦ (F.groupSource g v : ℤ))
      (fun v ↦ (p.target v : ℤ)) = 0 := by
  classical
  let s := atGenericTarget (MvPolynomial.rename Sum.swap (F.primes.factor g))
  have hs : s ∈ semiInvariants (TargetFunctionField p.source) p.target
      (eulerWeightLeft (F.groupSource g)) := by
    rw [← F.targetWeight g]
    exact F.primes.target_character g
  have hs0 : s ≠ 0 := by
    simpa only [s, genericRight_eq_atGenericTarget] using
      (F.primes.flip_generic_irreducible g).ne_zero
  have hex : ∃ x : RepVar p.target → TargetFunctionField p.source,
      MvPolynomial.eval x s ≠ 0 := by
    by_contra! hx
    apply hs0
    apply MvPolynomial.funext
    intro x
    simpa using hx x
  obtain ⟨x, hx⟩ := hex
  let B : CoordRep (TargetFunctionField p.source) p.quiver.Vertex p.target :=
    (arrowCoords p.target p.target _).symm x
  have he : arrowCoords p.target p.target _ B = x := LinearEquiv.apply_symm_apply _ x
  have hw := weight_eq_zero_of_eval_ne_zero hs B (by simpa only [he] using hx)
  have hweight : Reduction.coordLeftEulerWeight (F.groupSource g) =
      eulerWeightLeft (F.groupSource g) := by
    ext v
    exact Reduction.coordLeftEulerWeight_eq_eulerForm _ _
  rw [← hweight, Reduction.weight_coordLeftEulerWeight] at hw
  exact hw

/-- Source group dimensions supply square determinant indices. -/
def groupSource_indexing (g : Fin F.primes.count) :
    AIdx (F.groupSource g) p.target ≃ VIdx (F.groupSource g) p.target :=
  Reduction.schofieldIndexOfEulerZero _ _ (F.groupSource_euler_zero g)

/-- The source representation obtained by taking the sum of its group representations. -/
def splitSource {K : Type} [Field K]
    (A : ∀ g, CoordRep K p.quiver.Vertex (F.groupSource g)) :
    CoordRep K p.quiver.Vertex p.source :=
  (funext F.source_sum) ▸ coordinateDirectSum F.groupSource A

/-- Source splitting multiplies the target determinant sections, with one common sign. -/
theorem targetDeterminant_splitSource :
    ∃ ε : ℤˣ, ∀ A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g),
      targetDeterminant F.indexing (F.splitSource A) =
        ε • ∏ g, targetDeterminant (F.groupSource_indexing g) (A g) := by
  let h := funext F.source_sum
  let τ : AIdx (fun v ↦ ∑ g, F.groupSource g v) p.target ≃
      VIdx (fun v ↦ ∑ g, F.groupSource g v) p.target := h.symm ▸ F.indexing
  obtain ⟨ε, hε⟩ := targetDeterminant_prod_left_fin F.groupSource p.target τ
    F.groupSource_indexing
  refine ⟨ε, fun A ↦ ?_⟩
  have he : targetDeterminant F.indexing (F.splitSource A) =
      targetDeterminant τ (coordinateDirectSum F.groupSource A) := by
    apply MvPolynomial.funext
    intro y
    let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords p.target p.target ℂ).symm y
    have hy : arrowCoords p.target p.target ℂ B = y := LinearEquiv.apply_symm_apply _ y
    rw [← hy]
    change MvPolynomial.eval _ (Reduction.schofieldPolyRight _ _) =
      MvPolynomial.eval _ (Reduction.schofieldPolyRight _ _)
    rw [Reduction.eval_schofieldPolyRight, Reduction.eval_schofieldPolyRight]
    have hcast {a a' : p.quiver.Vertex → ℕ} (e : a = a')
        (τ : AIdx a' p.target ≃ VIdx a' p.target)
        (A : CoordRep ℂ p.quiver.Vertex a) (B : CoordRep ℂ p.quiver.Vertex p.target) :
        schofieldDet τ (e ▸ A) B = schofieldDet (e.symm ▸ τ) A B := by
      cases e
      rfl
    exact hcast h F.indexing _ B
  exact he.trans (hε A)

/-- Splitting a target multiplies its source determinant evaluations, with a uniform sign. -/
theorem schofieldPolyLeft_splitTarget :
    ∃ ε : ℤˣ, ∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g),
      schofieldPolyLeft F.indexing (F.splitTarget B) =
        ε • ∏ g, schofieldPolyLeft (F.groupTarget_indexing g) (B g) := by
  let h := funext F.target_sum
  let τ : AIdx p.source (fun v ↦ ∑ g, F.groupTarget g v) ≃
      VIdx p.source (fun v ↦ ∑ g, F.groupTarget g v) := h.symm ▸ F.indexing
  obtain ⟨ε, hε⟩ := schofieldPolyLeft_prod_right_fin (k := ℂ) p.source F.groupTarget τ
    F.groupTarget_indexing
  refine ⟨ε, fun B ↦ ?_⟩
  have he : schofieldPolyLeft F.indexing (F.splitTarget B) =
      schofieldPolyLeft τ (coordinateDirectSum F.groupTarget B) := by
    apply MvPolynomial.funext
    intro x
    let A : CoordRep ℂ p.quiver.Vertex p.source := (arrowCoords p.source p.source ℂ).symm x
    have hx : arrowCoords p.source p.source ℂ A = x := LinearEquiv.apply_symm_apply _ x
    rw [← hx, eval_schofieldPolyLeft, eval_schofieldPolyLeft]
    have hcast {b b' : p.quiver.Vertex → ℕ} (e : b = b')
        (τ : AIdx p.source b' ≃ VIdx p.source b')
        (A : CoordRep ℂ p.quiver.Vertex p.source) (B : CoordRep ℂ p.quiver.Vertex b) :
        schofieldDet τ A (e ▸ B) = schofieldDet (e.symm ▸ τ) A B := by
      cases e
      rfl
    exact hcast h F.indexing A _
  exact he.trans (hε B)

/-- Fixed-dimension spanning at the group targets and multiplication surjectivity
identify the split-target source span with the complete original source unit space. -/
theorem split_source_span (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex) :
    Submodule.span ℂ (Set.range
      fun B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g) ↦
        schofieldPolyLeft F.indexing (F.splitTarget B)) =
      semiInvariants ℂ p.source (eulerWeightRight p.target) := by
  classical
  obtain ⟨ε, hε⟩ := F.schofieldPolyLeft_splitTarget
  have he := MvPolynomial.span_range_eq_of_associated_values
    (fun B ↦ schofieldPolyLeft F.indexing (F.splitTarget B))
    (fun B ↦ ∏ g, schofieldPolyLeft (F.groupTarget_indexing g) (B g))
    (fun B ↦ by rw [hε]; exact associated_zunit_smul ε _)
  rw [he, Submodule.span_range_independent_product]
  have hprod := F.primes.source_unit_eq_prod hp.2.1
    (determinantPolynomial_ne_zero_of_positive F.indexing hp.1.1)
    (hS p.source p.target F.indexing).symm
  rw [hprod]
  apply Finset.prod_congr rfl
  intro g _
  rw [F.sourceWeight g]
  exact (hS p.source (F.groupTarget g) (F.groupTarget_indexing g)).symm

/-- The full target unit system is separated by split targets whenever the split
source determinants span the complete source space. -/
theorem full_split_evaluation_separates (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (s : MvPolynomial (RepVar p.target) ℂ)
    (hs : s ∈ semiInvariants ℂ p.target (eulerWeightLeft p.source))
    (hz : ∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ (F.splitTarget B)) s = 0) :
    s = 0 := by
  let c : CoordRep ℂ p.quiver.Vertex p.target → CoordRep ℂ p.quiver.Vertex p.source → ℂ :=
    fun B A ↦ schofieldDet F.indexing A B
  have es : (semiInvariants ℂ p.source (eulerWeightRight p.target)).map
      (Reduction.polynomialEvaluation p.source) = rowSpan c := by
    rw [hS p.source p.target F.indexing, Submodule.map_span, ← Set.range_comp']
    congr 2
    funext B A
    exact eval_schofieldPolyLeft F.indexing A B
  have et : (semiInvariants ℂ p.target (eulerWeightLeft p.source)).map
      (Reduction.polynomialEvaluation p.target) = columnSpan c := by
    rw [← F.full_unit, Submodule.map_span, ← Set.range_comp']
    congr 2
    funext A B
    exact Reduction.eval_schofieldPolyRight F.indexing A B
  have er : Submodule.span ℂ (Set.range fun B ↦ c (F.splitTarget B)) = rowSpan c := by
    have hm := congrArg (Submodule.map (Reduction.polynomialEvaluation p.source))
      (F.split_source_span hp hS)
    rw [Submodule.map_span, ← Set.range_comp'] at hm
    have he : (fun B ↦ Reduction.polynomialEvaluation p.source
        (schofieldPolyLeft F.indexing (F.splitTarget B))) =
        fun B ↦ c (F.splitTarget B) := by
      funext B A
      exact eval_schofieldPolyLeft F.indexing A (F.splitTarget B)
    rw [he, es] at hm
    exact hm
  have ht : Reduction.polynomialEvaluation p.target s ∈ columnSpan c := by
    rw [← et]
    exact Submodule.mem_map_of_mem hs
  have he := column_eq_zero_of_restricted_rows_span c F.splitTarget er
    ⟨Reduction.polynomialEvaluation p.target s, ht⟩ hz
  apply Reduction.polynomialEvaluation_injective p.target
  exact (congrArg Subtype.val he).trans (map_zero _).symm

/-- A fixed nonzero complementary section embeds each target factor space in the
full unit space, so the same split targets separate every target factor space. -/
theorem group_split_evaluation_separates (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (g : Fin F.primes.count) (s : MvPolynomial (RepVar p.target) ℂ)
    (hs : s ∈ semiInvariants ℂ p.target (eulerWeightLeft (F.groupSource g)))
    (hz : ∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (F.groupTarget h),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ (F.splitTarget B)) s = 0) :
    s = 0 := by
  classical
  obtain ⟨A, hA⟩ := exists_nonzero_targetDeterminant F.indexing hp.1.1
  let r (i : Fin F.primes.count) :=
    MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ A)
      (MvPolynomial.rename Sum.swap (F.primes.factor i))
  have hr (i) : r i ∈ semiInvariants ℂ p.target (F.primes.targetWeight i) :=
    specializeRight_mem_semiInvariants_of_generic (F.primes.target_character i) _
  have hfac : Associated (targetDeterminant F.indexing A) (∏ i, r i) := by
    have he := (F.primes.factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)).map
      (MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ A))
    simpa only [map_prod, specializeRight_flip_determinantPolynomial, r] using he
  have hprod0 : (∏ i, r i) ≠ 0 := hfac.ne_zero_iff.mp hA
  have hr0 (i) : r i ≠ 0 := (Finset.prod_ne_zero_iff.mp hprod0) i (Finset.mem_univ i)
  let t := ∏ i ∈ Finset.univ.erase g, r i
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i
  let f (i : Fin F.primes.count) := if i = g then s else r i
  have hf (i) : f i ∈ semiInvariants ℂ p.target (F.primes.targetWeight i) := by
    by_cases hi : i = g
    · subst i
      simpa only [f, ite_eq_left, F.targetWeight g] using hs
    · simpa only [f, hi, ite_false] using hr i
  have hm := Submodule.independent_product_mem
    (fun i ↦ semiInvariants ℂ p.target (F.primes.targetWeight i)) f hf
  have hst : s * t ∈ semiInvariants ℂ p.target (eulerWeightLeft p.source) := by
    rw [F.primes.target_unit_eq_prod hp.2.2.1
      (determinantPolynomial_ne_zero_of_positive F.indexing hp.1.1) F.full_unit]
    have he : (∏ i, f i) = s * t := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ g)]
      simp only [f, ite_eq_left]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simp only [hi, ite_false]
    exact he ▸ hm
  have hzero : s * t = 0 := F.full_split_evaluation_separates hp hS _ hst (fun B ↦ by
    rw [map_mul, hz B, zero_mul])
  exact (mul_eq_zero.mp hzero).resolve_right ht0

/-- Projective identification of every prime factor on a nonzero split source.
This is the finite-group form of the rank-two uniqueness argument F7. -/
theorem associated_factor_splitSource (hp : p.IsReduced)
    (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (hA : targetDeterminant F.indexing (F.splitSource A) ≠ 0) :
    ∀ g, Associated
      (MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ (F.splitSource A))
        (MvPolynomial.rename Sum.swap (F.primes.factor g)))
      (targetDeterminant (F.groupSource_indexing g) (A g)) := by
  classical
  let f (g : Fin F.primes.count) :=
    MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ (F.splitSource A))
      (MvPolynomial.rename Sum.swap (F.primes.factor g))
  let d (g : Fin F.primes.count) := targetDeterminant (F.groupSource_indexing g) (A g)
  let M (g : Fin F.primes.count) := semiInvariants ℂ p.target (F.primes.targetWeight g)
  have hf (g) : f g ∈ M g :=
    specializeRight_mem_semiInvariants_of_generic (F.primes.target_character g) _
  have hd (g) : d g ∈ M g := by
    have hw : Reduction.coordLeftEulerWeight (F.groupSource g) =
        F.primes.targetWeight g := by
      rw [F.targetWeight g]
      ext v
      exact Reduction.coordLeftEulerWeight_eq_eulerForm _ _
    simpa only [d, M, targetDeterminant, Reduction.schofieldPolyRight, hw] using
      Reduction.schofieldPolyRight_mem_semiInvariants (F.groupSource_indexing g) (A g)
  have hfac : Associated (targetDeterminant F.indexing (F.splitSource A)) (∏ g, f g) := by
    have he := (F.primes.factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)).map
      (MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ (F.splitSource A)))
    simpa only [map_prod, specializeRight_flip_determinantPolynomial, f] using he
  obtain ⟨ε, hε⟩ := F.targetDeterminant_splitSource
  have hsplit : Associated (targetDeterminant F.indexing (F.splitSource A)) (∏ g, d g) := by
    rw [hε A]
    exact associated_zunit_smul ε _
  apply MvPolynomial.associated_values_of_associated_products M f d hf hd
    (hfac.ne_zero_iff.mp hA) (hfac.symm.trans hsplit)
  intro t ht ht0
  have he := F.primes.target_unit_eq_prod hp.2.2.1
    (determinantPolynomial_ne_zero_of_positive F.indexing hp.1.1) F.full_unit
  change t ∈ ∏ g, semiInvariants ℂ p.target (F.primes.targetWeight g) at ht
  rw [← he] at ht
  exact hp.2.2.2.2.2.2.2.2 t ht ht0

/-- The projective identification on nonzero split targets is the source-space analogue. -/
theorem associated_factor_splitTarget (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (hB : schofieldPolyLeft F.indexing (F.splitTarget B) ≠ 0) :
    ∀ g, Associated
      (MvPolynomial.specializeRight (arrowCoords p.target p.target ℂ (F.splitTarget B))
        (F.primes.factor g))
      (schofieldPolyLeft (F.groupTarget_indexing g) (B g)) := by
  classical
  let f (g : Fin F.primes.count) :=
    MvPolynomial.specializeRight (arrowCoords p.target p.target ℂ (F.splitTarget B))
      (F.primes.factor g)
  let d (g : Fin F.primes.count) := schofieldPolyLeft (F.groupTarget_indexing g) (B g)
  let M (g : Fin F.primes.count) := semiInvariants ℂ p.source (F.primes.sourceWeight g)
  have hf (g) : f g ∈ M g :=
    specializeRight_mem_semiInvariants_of_generic (F.primes.source_character g) _
  have hd (g) : d g ∈ M g := by
    simpa only [d, M, F.sourceWeight g] using
      schofieldPolyLeft_mem_semiInvariants (F.groupTarget_indexing g) (B g)
  have hfac : Associated (schofieldPolyLeft F.indexing (F.splitTarget B)) (∏ g, f g) := by
    have he := F.primes.factorization.map
      (MvPolynomial.specializeRight (arrowCoords p.target p.target ℂ (F.splitTarget B)))
    simpa only [map_prod, specializeRight_determinantPolynomial, f] using he
  obtain ⟨ε, hε⟩ := F.schofieldPolyLeft_splitTarget
  have hsplit : Associated (schofieldPolyLeft F.indexing (F.splitTarget B)) (∏ g, d g) := by
    rw [hε B]
    exact associated_zunit_smul ε _
  apply MvPolynomial.associated_values_of_associated_products M f d hf hd
    (hfac.ne_zero_iff.mp hB) (hfac.symm.trans hsplit)
  intro t ht ht0
  have he := F.primes.source_unit_eq_prod hp.2.1
    (determinantPolynomial_ne_zero_of_positive F.indexing hp.1.1)
    (hS p.source p.target F.indexing).symm
  change t ∈ ∏ g, semiInvariants ℂ p.source (F.primes.sourceWeight g) at ht
  rw [← he] at ht
  exact hp.2.2.2.2.2.2.1 t ht ht0

/-- Fixed-dimension target spanning likewise identifies the split-source target span. -/
theorem split_target_span (hp : p.IsReduced)
    (hT : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex) :
    Submodule.span ℂ (Set.range
      fun A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g) ↦
        targetDeterminant F.indexing (F.splitSource A)) =
      semiInvariants ℂ p.target (eulerWeightLeft p.source) := by
  classical
  obtain ⟨ε, hε⟩ := F.targetDeterminant_splitSource
  have he := MvPolynomial.span_range_eq_of_associated_values
    (fun A ↦ targetDeterminant F.indexing (F.splitSource A))
    (fun A ↦ ∏ g, targetDeterminant (F.groupSource_indexing g) (A g))
    (fun A ↦ by rw [hε]; exact associated_zunit_smul ε _)
  rw [he, Submodule.span_range_independent_product,
    F.primes.target_unit_eq_prod hp.2.2.1
      (determinantPolynomial_ne_zero_of_positive F.indexing hp.1.1) F.full_unit]
  apply Finset.prod_congr rfl
  intro g _
  have hw : Reduction.coordLeftEulerWeight (F.groupSource g) = F.primes.targetWeight g := by
    rw [F.targetWeight g]
    ext v
    exact Reduction.coordLeftEulerWeight_eq_eulerForm _ _
  change Submodule.span ℂ (Set.range fun A ↦
    Reduction.schofieldPolyRight (F.groupSource_indexing g) A) = _
  rw [← hw]
  exact (hT (F.groupSource g) p.target (F.groupSource_indexing g)).symm

/-- Both spanning directions supply a perpendicular split source and split target. -/
theorem exists_nonzero_split_pair (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hT : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex) :
    ∃ (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g)),
      schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0 := by
  have hex : ∃ A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g),
      targetDeterminant F.indexing (F.splitSource A) ≠ 0 := by
    by_contra! hz
    obtain ⟨A₀, hA₀⟩ := exists_nonzero_targetDeterminant F.indexing hp.1.1
    have hm : targetDeterminant F.indexing A₀ ∈
        semiInvariants ℂ p.target (eulerWeightLeft p.source) := by
      rw [← F.full_unit]
      exact Submodule.subset_span (Set.mem_range_self A₀)
    rw [← F.split_target_span hp hT] at hm
    have he : Submodule.span ℂ (Set.range
        fun A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g) ↦
          targetDeterminant F.indexing (F.splitSource A)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨A, rfl⟩
      exact hz A
    rw [he, Submodule.mem_bot] at hm
    exact hA₀ hm
  obtain ⟨A, hA⟩ := hex
  have hm : targetDeterminant F.indexing (F.splitSource A) ∈
      semiInvariants ℂ p.target (eulerWeightLeft p.source) := by
    rw [← F.full_unit]
    exact Submodule.subset_span (Set.mem_range_self (F.splitSource A))
  have hexB : ∃ B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ (F.splitTarget B))
        (targetDeterminant F.indexing (F.splitSource A)) ≠ 0 := by
    by_contra! hz
    exact hA (F.full_split_evaluation_separates hp hS _ hm hz)
  obtain ⟨B, hB⟩ := hexB
  refine ⟨A, B, ?_⟩
  change MvPolynomial.eval _
    (Reduction.schofieldPolyRight F.indexing (F.splitSource A)) ≠ 0 at hB
  rw [Reduction.eval_schofieldPolyRight] at hB
  exact hB

/-- The value of one mixed prime on a pair of representations. -/
def factorValue (A : CoordRep ℂ p.quiver.Vertex p.source)
    (B : CoordRep ℂ p.quiver.Vertex p.target) (g : Fin F.primes.count) : ℂ :=
  MvPolynomial.eval (coords A B) (F.primes.factor g)

/-- Source evaluation of a target-specialized factor recovers its scalar value. -/
theorem eval_source_factor (A : CoordRep ℂ p.quiver.Vertex p.source)
    (B : CoordRep ℂ p.quiver.Vertex p.target) (g : Fin F.primes.count) :
    MvPolynomial.eval (arrowCoords p.source p.source ℂ A)
      (MvPolynomial.specializeRight (arrowCoords p.target p.target ℂ B) (F.primes.factor g)) =
        F.factorValue A B g := by
  rw [MvPolynomial.eval_specializeRight]
  rfl

/-- Target evaluation of a source-specialized factor recovers its scalar value. -/
theorem eval_target_factor (A : CoordRep ℂ p.quiver.Vertex p.source)
    (B : CoordRep ℂ p.quiver.Vertex p.target) (g : Fin F.primes.count) :
    MvPolynomial.eval (arrowCoords p.target p.target ℂ B)
      (MvPolynomial.specializeRight (arrowCoords p.source p.source ℂ A)
        (MvPolynomial.rename Sum.swap (F.primes.factor g))) = F.factorValue A B g := by
  rw [MvPolynomial.eval_specializeRight, MvPolynomial.eval_rename]
  congr 2
  funext i
  cases i <;> rfl

/-- The scalar determinant is the product of prime values times a fixed scalar unit. -/
theorem exists_scalar_factorization : ∃ c : ℂˣ,
    ∀ (A : CoordRep ℂ p.quiver.Vertex p.source) (B : CoordRep ℂ p.quiver.Vertex p.target),
      schofieldDet F.indexing A B = (c : ℂ) * ∏ g, F.factorValue A B g := by
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated F.primes.factorization
  refine ⟨c, fun A B ↦ ?_⟩
  have he : MvPolynomial.eval (coords A B) (determinantPolynomial F.indexing) =
      schofieldDet F.indexing A B := by
    change MvPolynomial.eval (Sum.elim (arrowCoords p.source p.source ℂ A)
      (arrowCoords p.target p.target ℂ B)) (determinantPolynomial F.indexing) = _
    rw [← MvPolynomial.eval_specializeRight, specializeRight_determinantPolynomial,
      eval_schofieldPolyLeft]
  have hv := congrArg (MvPolynomial.eval (coords A B)) hc
  rw [map_mul, MvPolynomial.eval_C, map_prod] at hv
  exact he.symm.trans hv

/-- Varying different source and target slots gives a rectangular identity for the
full split kernel. Projective uniqueness is used on the source side for all other
prime groups, and on the target side for the remaining group. -/
theorem split_rectangle_off_diagonal (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (i j : Fin F.primes.count) (hij : i ≠ j)
    (A A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (hAeq : ∀ g, g ≠ i → A g = A₀ g) (hBeq : ∀ g, g ≠ j → B g = B₀ g)
    (hA : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B₀) ≠ 0)
    (hB : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B) ≠ 0)
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0) :
    schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) *
        schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) =
      schofieldDet F.indexing (F.splitSource A) (F.splitTarget B₀) *
        schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B) := by
  have ha (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
      (h : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0) :
      targetDeterminant F.indexing (F.splitSource A) ≠ 0 := by
    intro hz
    apply h
    rw [← Reduction.eval_schofieldPolyRight F.indexing (F.splitSource A) (F.splitTarget B)]
    change MvPolynomial.eval _ (targetDeterminant F.indexing (F.splitSource A)) = 0
    rw [hz, map_zero]
  have hb (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
      (h : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0) :
      schofieldPolyLeft F.indexing (F.splitTarget B) ≠ 0 := by
    intro hz
    apply h
    rw [← eval_schofieldPolyLeft F.indexing (F.splitSource A) (F.splitTarget B), hz, map_zero]
  have hf (g : Fin F.primes.count) :
      F.factorValue (F.splitSource A) (F.splitTarget B) g *
          F.factorValue (F.splitSource A₀) (F.splitTarget B₀) g =
        F.factorValue (F.splitSource A) (F.splitTarget B₀) g *
          F.factorValue (F.splitSource A₀) (F.splitTarget B) g := by
    by_cases hgi : g = i
    · subst g
      have he := (F.associated_factor_splitTarget hp hS B (hb A₀ B hB) i).trans
        (by simpa only [hBeq i hij] using
          (F.associated_factor_splitTarget hp hS B₀ (hb A₀ B₀ h₀) i).symm)
      have hr := MvPolynomial.eval_rectangle_of_associated he
        (arrowCoords p.source p.source ℂ (F.splitSource A))
        (arrowCoords p.source p.source ℂ (F.splitSource A₀))
      simpa only [F.eval_source_factor, mul_comm] using hr
    · have he := (F.associated_factor_splitSource hp A (ha A B₀ hA) g).trans
        (by simpa only [hAeq g hgi] using
          (F.associated_factor_splitSource hp A₀ (ha A₀ B₀ h₀) g).symm)
      have hr := MvPolynomial.eval_rectangle_of_associated he
        (arrowCoords p.target p.target ℂ (F.splitTarget B))
        (arrowCoords p.target p.target ℂ (F.splitTarget B₀))
      simpa only [F.eval_target_factor] using hr
  have hprod := Finset.prod_congr (s₁ := Finset.univ) rfl fun g _ ↦ hf g
  simp only [Finset.prod_mul_distrib] at hprod
  obtain ⟨c, hc⟩ := F.exists_scalar_factorization
  rw [hc, hc, hc, hc]
  calc
    ((c : ℂ) * _) * ((c : ℂ) * _) = ((c : ℂ) * c) *
        ((∏ g, F.factorValue (F.splitSource A) (F.splitTarget B) g) *
          (∏ g, F.factorValue (F.splitSource A₀) (F.splitTarget B₀) g)) := by ring
    _ = _ := by rw [hprod]; ring

/-- The source split determinant identity evaluated at an arbitrary target. -/
theorem schofieldDet_splitSource :
    ∃ c : ℂˣ, ∀ (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : CoordRep ℂ p.quiver.Vertex p.target),
      schofieldDet F.indexing (F.splitSource A) B =
        (c : ℂ) * ∏ g, schofieldDet (F.groupSource_indexing g) (A g) B := by
  obtain ⟨ε, hε⟩ := F.targetDeterminant_splitSource
  refine ⟨Units.mk0 ((ε : ℤ) : ℂ)
    ((ε.isUnit.map (Int.castRingHom ℂ)).ne_zero), fun A B ↦ ?_⟩
  have he := congrArg (MvPolynomial.eval (arrowCoords p.target p.target ℂ B)) (hε A)
  change MvPolynomial.eval _ (Reduction.schofieldPolyRight F.indexing (F.splitSource A)) =
    MvPolynomial.eval _ (ε • ∏ g, Reduction.schofieldPolyRight (F.groupSource_indexing g)
      (A g)) at he
  simpa only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod,
    Reduction.eval_schofieldPolyRight, Units.val_mk0] using he

/-- Finite target splitting with an arbitrary source dimension and supplied block indices. -/
theorem schofieldDet_splitTarget_indexing {a : p.quiver.Vertex → ℕ}
    (τ : AIdx a p.target ≃ VIdx a p.target)
    (τg : ∀ g, AIdx a (F.groupTarget g) ≃ VIdx a (F.groupTarget g)) :
    ∃ c : ℂˣ, ∀ (A : CoordRep ℂ p.quiver.Vertex a)
      (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g)),
      schofieldDet τ A (F.splitTarget B) = (c : ℂ) * ∏ g, schofieldDet (τg g) A (B g) := by
  let h := funext F.target_sum
  let τ' : AIdx a (fun v ↦ ∑ g, F.groupTarget g v) ≃
      VIdx a (fun v ↦ ∑ g, F.groupTarget g v) := h.symm ▸ τ
  obtain ⟨ε, hε⟩ := schofieldDet_prod_right_fin (k := ℂ) a F.groupTarget τ' τg
  refine ⟨Units.mk0 ((ε : ℤ) : ℂ)
    ((ε.isUnit.map (Int.castRingHom ℂ)).ne_zero), fun A B ↦ ?_⟩
  have hcast {b b' : p.quiver.Vertex → ℕ} (e : b = b')
      (τ : AIdx a b' ≃ VIdx a b')
      (A : CoordRep ℂ p.quiver.Vertex a) (B : CoordRep ℂ p.quiver.Vertex b) :
      schofieldDet τ A (e ▸ B) = schofieldDet (e.symm ▸ τ) A B := by
    cases e
    rfl
  rw [show schofieldDet τ A (F.splitTarget B) =
    schofieldDet τ' A (coordinateDirectSum F.groupTarget B) from hcast h τ A _]
  simpa only [Units.smul_def, zsmul_eq_mul, Units.val_mk0] using hε A B

/-- A perpendicular split pair makes every cross pair positive and hence balanced. -/
theorem cross_positive_of_split_pair
    (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0) :
    ∀ g h, IsPositivePair (F.groupSource g) (F.groupTarget h) := by
  obtain ⟨c, hc⟩ := F.schofieldDet_splitSource
  have hprod : (∏ g, schofieldDet (F.groupSource_indexing g) (A g) (F.splitTarget B)) ≠ 0 := by
    intro hz
    exact h₀ (by rw [hc, hz, mul_zero])
  intro g h
  have hg := Finset.prod_ne_zero_iff.mp hprod g (Finset.mem_univ g)
  let e := funext F.target_sum
  let τ : AIdx (F.groupSource g) (fun v ↦ ∑ h, F.groupTarget h v) ≃
      VIdx (F.groupSource g) (fun v ↦ ∑ h, F.groupTarget h v) :=
    e.symm ▸ F.groupSource_indexing g
  have hcast {b b' : p.quiver.Vertex → ℕ} (e : b = b')
      (τ : AIdx (F.groupSource g) b' ≃ VIdx (F.groupSource g) b')
      (A : CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : CoordRep ℂ p.quiver.Vertex b) :
      schofieldDet τ A (e ▸ B) = schofieldDet (e.symm ▸ τ) A B := by
    cases e
    rfl
  have he : schofieldDet τ (A g) (coordinateDirectSum F.groupTarget B) ≠ 0 := by
    intro hz
    exact hg ((hcast e (F.groupSource_indexing g) (A g) _).trans hz)
  exact positive_blocks_of_split_det_ne_zero (F.groupSource g) F.groupTarget τ (A g) B he h

/-- Simultaneous splitting gives the product of all cross determinant kernels. -/
theorem schofieldDet_split_both
    (τ : ∀ g h, AIdx (F.groupSource g) (F.groupTarget h) ≃
      VIdx (F.groupSource g) (F.groupTarget h)) :
    ∃ c : ℂˣ, ∀ (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
      (B : ∀ h, CoordRep ℂ p.quiver.Vertex (F.groupTarget h)),
      schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) =
        (c : ℂ) * ∏ g, ∏ h, schofieldDet (τ g h) (A g) (B h) := by
  classical
  obtain ⟨c, hc⟩ := F.schofieldDet_splitSource
  choose d hd using fun g ↦ F.schofieldDet_splitTarget_indexing
    (F.groupSource_indexing g) (τ g)
  refine ⟨c * ∏ g, d g, fun A B ↦ ?_⟩
  rw [hc]
  simp_rw [hd]
  simp only [Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod, mul_assoc]

/-- Nonvanishing of the full kernel forces nonvanishing of every source row factor. -/
theorem source_reference_ne_zero
    (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0)
    (i : Fin F.primes.count) :
    schofieldDet (F.groupSource_indexing i) (A i) (F.splitTarget B) ≠ 0 := by
  obtain ⟨c, hc⟩ := F.schofieldDet_splitSource
  have hn : (∏ g, schofieldDet (F.groupSource_indexing g) (A g) (F.splitTarget B)) ≠ 0 := by
    intro hz
    exact h₀ (by rw [hc, hz, mul_zero])
  exact Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)

/-- The analogous nonvanishing for every target column factor. -/
theorem target_reference_ne_zero
    (A : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A) (F.splitTarget B) ≠ 0)
    (j : Fin F.primes.count) :
    schofieldDet (F.groupTarget_indexing j) (F.splitSource A) (B j) ≠ 0 := by
  obtain ⟨c, hc⟩ := F.schofieldDet_splitTarget_indexing F.indexing F.groupTarget_indexing
  have hn : (∏ g, schofieldDet (F.groupTarget_indexing g) (F.splitSource A) (B g)) ≠ 0 := by
    intro hz
    exact h₀ (by rw [hc, hz, mul_zero])
  exact Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)

/-- Updating one source slot preserves nonvanishing on its nonvanishing strip. -/
theorem source_update_ne_zero
    (A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0)
    (i : Fin F.primes.count) (A : CoordRep ℂ p.quiver.Vertex (F.groupSource i))
    (hA : schofieldDet (F.groupSource_indexing i) A (F.splitTarget B₀) ≠ 0) :
    schofieldDet F.indexing (F.splitSource (Function.update A₀ i A))
      (F.splitTarget B₀) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := F.schofieldDet_splitSource
  rw [hc]
  apply mul_ne_zero c.ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro g _
  by_cases hg : g = i
  · subst g
    simpa only [Function.update_self] using hA
  · simpa only [Function.update_of_ne hg] using F.source_reference_ne_zero A₀ B₀ h₀ g

/-- Updating one target slot preserves nonvanishing on its nonvanishing strip. -/
theorem target_update_ne_zero
    (A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0)
    (j : Fin F.primes.count) (B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j))
    (hB : schofieldDet (F.groupTarget_indexing j) (F.splitSource A₀) B ≠ 0) :
    schofieldDet F.indexing (F.splitSource A₀)
      (F.splitTarget (Function.update B₀ j B)) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := F.schofieldDet_splitTarget_indexing F.indexing F.groupTarget_indexing
  rw [hc]
  apply mul_ne_zero c.ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro g _
  by_cases hg : g = j
  · subst g
    simpa only [Function.update_self] using hB
  · simpa only [Function.update_of_ne hg] using F.target_reference_ne_zero A₀ B₀ h₀ g

/-- Cancel the separated cross factors to obtain a rectangular identity for an
individual off-diagonal cross determinant on the two nonvanishing strips. -/
theorem cross_rectangle_on_nonzero_strips (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (τ : ∀ g h, AIdx (F.groupSource g) (F.groupTarget h) ≃
      VIdx (F.groupSource g) (F.groupTarget h))
    (A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0)
    (i j : Fin F.primes.count) (hij : i ≠ j)
    (A : CoordRep ℂ p.quiver.Vertex (F.groupSource i))
    (B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j))
    (hA : schofieldDet (F.groupSource_indexing i) A (F.splitTarget B₀) ≠ 0)
    (hB : schofieldDet (F.groupTarget_indexing j) (F.splitSource A₀) B ≠ 0) :
    schofieldDet (τ i j) A B * schofieldDet (τ i j) (A₀ i) (B₀ j) =
      schofieldDet (τ i j) A (B₀ j) * schofieldDet (τ i j) (A₀ i) B := by
  classical
  let Ax := Function.update A₀ i A
  let By := Function.update B₀ j B
  have hx := F.source_update_ne_zero A₀ B₀ h₀ i A hA
  have hy := F.target_update_ne_zero A₀ B₀ h₀ j B hB
  have hr := F.split_rectangle_off_diagonal hp hS i j hij Ax A₀ By B₀
    (fun g hg ↦ Function.update_of_ne hg _ _)
    (fun g hg ↦ Function.update_of_ne hg _ _) hx hy h₀
  let e₁ (g : Fin F.primes.count × Fin F.primes.count) :=
    schofieldDet (τ g.1 g.2) (Ax g.1) (By g.2)
  let e₂ (g : Fin F.primes.count × Fin F.primes.count) :=
    schofieldDet (τ g.1 g.2) (A₀ g.1) (B₀ g.2)
  let e₃ (g : Fin F.primes.count × Fin F.primes.count) :=
    schofieldDet (τ g.1 g.2) (Ax g.1) (B₀ g.2)
  let e₄ (g : Fin F.primes.count × Fin F.primes.count) :=
    schofieldDet (τ g.1 g.2) (A₀ g.1) (By g.2)
  obtain ⟨c, hc⟩ := F.schofieldDet_split_both τ
  have hxy : schofieldDet F.indexing (F.splitSource Ax) (F.splitTarget By) =
      (c : ℂ) * ∏ g, e₁ g := by simpa only [Fintype.prod_prod_type, e₁] using hc Ax By
  have h00 : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) =
      (c : ℂ) * ∏ g, e₂ g := by simpa only [Fintype.prod_prod_type, e₂] using hc A₀ B₀
  have hx0 : schofieldDet F.indexing (F.splitSource Ax) (F.splitTarget B₀) =
      (c : ℂ) * ∏ g, e₃ g := by simpa only [Fintype.prod_prod_type, e₃] using hc Ax B₀
  have h0y : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget By) =
      (c : ℂ) * ∏ g, e₄ g := by simpa only [Fintype.prod_prod_type, e₄] using hc A₀ By
  have hprod : (∏ g, e₁ g) * (∏ g, e₂ g) = (∏ g, e₃ g) * (∏ g, e₄ g) := by
    apply mul_left_cancel₀ (mul_ne_zero c.ne_zero c.ne_zero)
    calc
      ((c : ℂ) * c) * ((∏ g, e₁ g) * (∏ g, e₂ g)) =
          ((c : ℂ) * (∏ g, e₁ g)) * ((c : ℂ) * (∏ g, e₂ g)) := by ring
      _ = ((c : ℂ) * (∏ g, e₃ g)) * ((c : ℂ) * (∏ g, e₄ g)) := by
        simpa only [hxy, h00, hx0, h0y] using hr
      _ = _ := by ring
  have h₃ : (∏ g, e₃ g) ≠ 0 := fun hz ↦ hx (by rw [hx0, hz, mul_zero])
  have h₄ : (∏ g, e₄ g) ≠ 0 := fun hz ↦ hy (by rw [h0y, hz, mul_zero])
  have he := Finset.rectangle_of_product_rectangle e₁ e₂ e₃ e₄ (i, j) hprod h₃ h₄
    (fun g hg ↦ ?_)
  · simpa only [e₁, e₂, e₃, e₄, Ax, By, Function.update_self] using he
  · by_cases hgi : g.1 = i
    · have hgj : g.2 ≠ j := by
        intro h
        exact hg (Prod.ext hgi h)
      simp only [e₁, e₂, e₃, e₄, By, Function.update_of_ne hgj]
    · simp only [e₁, e₂, e₃, e₄, Ax, Function.update_of_ne hgi]
      ring

/-- Every cross determinant is nonzero at a perpendicular split reference pair. -/
theorem cross_reference_ne_zero
    (τ : ∀ g h, AIdx (F.groupSource g) (F.groupTarget h) ≃
      VIdx (F.groupSource g) (F.groupTarget h))
    (A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0)
    (i j : Fin F.primes.count) : schofieldDet (τ i j) (A₀ i) (B₀ j) ≠ 0 := by
  obtain ⟨c, hc⟩ := F.schofieldDet_split_both τ
  have hn : (∏ g, ∏ h, schofieldDet (τ g h) (A₀ g) (B₀ h)) ≠ 0 := by
    intro hz
    exact h₀ (by rw [hc, hz, mul_zero])
  exact Finset.prod_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) j (Finset.mem_univ j)

/-- The nonvanishing-strip rectangular identity extends polynomially to every
representation. Hence every off-diagonal source determinant space is a line. -/
theorem cross_circ_eq_one (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (τ : ∀ g h, AIdx (F.groupSource g) (F.groupTarget h) ≃
      VIdx (F.groupSource g) (F.groupTarget h))
    (A₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupSource g))
    (B₀ : ∀ g, CoordRep ℂ p.quiver.Vertex (F.groupTarget g))
    (h₀ : schofieldDet F.indexing (F.splitSource A₀) (F.splitTarget B₀) ≠ 0)
    (i j : Fin F.primes.count) (hij : i ≠ j) :
    circ ℂ (F.groupSource i) (F.groupTarget j) = 1 := by
  let P := schofieldPolyLeft (F.groupSource_indexing i) (F.splitTarget B₀)
  let Q := Reduction.schofieldPolyRight (F.groupTarget_indexing j) (F.splitSource A₀)
  let c := schofieldDet (τ i j) (A₀ i) (B₀ j)
  have hc : c ≠ 0 := F.cross_reference_ne_zero τ A₀ B₀ h₀ i j
  have hP : P ≠ 0 := by
    intro hz
    apply F.source_reference_ne_zero A₀ B₀ h₀ i
    have hv := congrArg (MvPolynomial.eval (arrowCoords _ _ ℂ (A₀ i))) hz
    change MvPolynomial.eval _
      (schofieldPolyLeft (F.groupSource_indexing i) (F.splitTarget B₀)) = 0 at hv
    rwa [eval_schofieldPolyLeft] at hv
  have hQ : Q ≠ 0 := by
    intro hz
    apply F.target_reference_ne_zero A₀ B₀ h₀ j
    have hv := congrArg (MvPolynomial.eval (arrowCoords _ _ ℂ (B₀ j))) hz
    change MvPolynomial.eval _
      (Reduction.schofieldPolyRight (F.groupTarget_indexing j) (F.splitSource A₀)) = 0 at hv
    rwa [Reduction.eval_schofieldPolyRight] at hv
  have hgood (A : CoordRep ℂ p.quiver.Vertex (F.groupSource i))
      (hA : schofieldDet (F.groupSource_indexing i) A (F.splitTarget B₀) ≠ 0) :
      ∀ B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j),
        schofieldDet (τ i j) A B * c =
          schofieldDet (τ i j) A (B₀ j) * schofieldDet (τ i j) (A₀ i) B := by
    let t := MvPolynomial.C c * Reduction.schofieldPolyRight (τ i j) A -
      MvPolynomial.C (schofieldDet (τ i j) A (B₀ j)) *
        Reduction.schofieldPolyRight (τ i j) (A₀ i)
    have ht : t = 0 := by
      apply MvPolynomial.eq_zero_of_eval_eq_zero_on_nonvanishing hQ
      intro y hy
      let B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j) :=
        (arrowCoords _ _ ℂ).symm y
      have he : arrowCoords _ _ ℂ B = y := LinearEquiv.apply_symm_apply _ y
      have hB : schofieldDet (F.groupTarget_indexing j) (F.splitSource A₀) B ≠ 0 := by
        change MvPolynomial.eval y
          (Reduction.schofieldPolyRight (F.groupTarget_indexing j) (F.splitSource A₀)) ≠ 0 at hy
        rw [← he, Reduction.eval_schofieldPolyRight] at hy
        exact hy
      rw [← he]
      simp only [t, map_sub, map_mul, MvPolynomial.eval_C, Reduction.eval_schofieldPolyRight]
      apply sub_eq_zero.mpr
      exact (mul_comm _ _).trans
        (F.cross_rectangle_on_nonzero_strips hp hS τ A₀ B₀ h₀ i j hij A B hA hB)
    intro B
    have hv := congrArg (MvPolynomial.eval (arrowCoords _ _ ℂ B)) ht
    simp only [t, map_sub, map_mul, MvPolynomial.eval_C,
      Reduction.eval_schofieldPolyRight, map_zero] at hv
    exact (mul_comm _ _).trans (sub_eq_zero.mp hv)
  have hall (B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j)) :
      ∀ A : CoordRep ℂ p.quiver.Vertex (F.groupSource i),
        schofieldDet (τ i j) A B * c =
          schofieldDet (τ i j) A (B₀ j) * schofieldDet (τ i j) (A₀ i) B := by
    let t := MvPolynomial.C c * schofieldPolyLeft (τ i j) B -
      MvPolynomial.C (schofieldDet (τ i j) (A₀ i) B) * schofieldPolyLeft (τ i j) (B₀ j)
    have ht : t = 0 := by
      apply MvPolynomial.eq_zero_of_eval_eq_zero_on_nonvanishing hP
      intro x hx
      let A : CoordRep ℂ p.quiver.Vertex (F.groupSource i) := (arrowCoords _ _ ℂ).symm x
      have he : arrowCoords _ _ ℂ A = x := LinearEquiv.apply_symm_apply _ x
      have hA : schofieldDet (F.groupSource_indexing i) A (F.splitTarget B₀) ≠ 0 := by
        change MvPolynomial.eval x
          (schofieldPolyLeft (F.groupSource_indexing i) (F.splitTarget B₀)) ≠ 0 at hx
        rw [← he, eval_schofieldPolyLeft] at hx
        exact hx
      rw [← he]
      simp only [t, map_sub, map_mul, MvPolynomial.eval_C, eval_schofieldPolyLeft]
      apply sub_eq_zero.mpr
      calc
        c * schofieldDet (τ i j) A B = schofieldDet (τ i j) A B * c := mul_comm _ _
        _ = _ := hgood A hA B
        _ = _ := mul_comm _ _
    intro A
    have hv := congrArg (MvPolynomial.eval (arrowCoords _ _ ℂ A)) ht
    simp only [t, map_sub, map_mul, MvPolynomial.eval_C, eval_schofieldPolyLeft,
      map_zero] at hv
    exact (mul_comm _ _).trans ((sub_eq_zero.mp hv).trans (mul_comm _ _))
  have hspan := MvPolynomial.span_range_eq_span_singleton_of_eval_rectangle
    (fun B : CoordRep ℂ p.quiver.Vertex (F.groupTarget j) ↦ schofieldPolyLeft (τ i j) B)
    (arrowCoords _ _ ℂ (A₀ i)) (B₀ j)
    (by simpa only [eval_schofieldPolyLeft] using hc) (fun B x ↦ ?_)
  · change Module.finrank ℂ (semiInvariants ℂ (F.groupSource i)
      (eulerWeightRight (F.groupTarget j))) = 1
    rw [hS _ _ (τ i j), hspan]
    apply finrank_span_singleton
    intro hz
    apply hc
    change schofieldDet (τ i j) (A₀ i) (B₀ j) = 0
    rw [← eval_schofieldPolyLeft _ (A₀ i) _, hz, map_zero]
  · let A : CoordRep ℂ p.quiver.Vertex (F.groupSource i) := (arrowCoords _ _ ℂ).symm x
    have he : arrowCoords _ _ ℂ A = x := LinearEquiv.apply_symm_apply _ x
    rw [← he, eval_schofieldPolyLeft, eval_schofieldPolyLeft,
      eval_schofieldPolyLeft, eval_schofieldPolyLeft]
    exact hall B A

/-- Both components of the rank input follow from the fixed-dimension spans. -/
theorem split_rank_of_fixed_spans (hp : p.IsReduced)
    (hS : Reduction.SourceDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hT : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex) :
    (∀ g h, g ≠ h → circ ℂ (F.groupSource g) (F.groupTarget h) = 1) ∧
    (∀ g (s : MvPolynomial (RepVar p.target) ℂ),
      s ∈ semiInvariants ℂ p.target (eulerWeightLeft (F.groupSource g)) →
      (∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (F.groupTarget h),
        MvPolynomial.eval (arrowCoords p.target p.target ℂ (F.splitTarget B)) s = 0) → s = 0) := by
  obtain ⟨A₀, B₀, h₀⟩ := F.exists_nonzero_split_pair hp hS hT
  let τ (g h : Fin F.primes.count) :=
    positivePairIndexing (F.cross_positive_of_split_pair A₀ B₀ h₀ g h)
  exact ⟨fun g h hgh ↦ F.cross_circ_eq_one hp hS τ A₀ B₀ h₀ g h hgh,
    F.group_split_evaluation_separates hp hS⟩

end FactorEulerDecompositionData

/-- The two prescribed-dimension spanning statements on every finite acyclic quiver. -/
def FactorFixedDimensionSpanningInput : Prop :=
  ∀ Q : FiniteAcyclicQuiver,
    Reduction.SourceDeterminantalSpanningInput ℂ Q.Vertex ∧
      Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex

/-- The rank input has no remaining algebraic obligation once the prescribed
spans are supplied. Its two components are proved together above. -/
theorem factorSplitRankInput_of_fixedSpans (hSpan : FactorFixedDimensionSpanningInput) :
    FactorSplitRankInput := by
  intro p hp F
  obtain ⟨hS, hT⟩ := hSpan p.quiver
  exact F.split_rank_of_fixed_spans hp hS hT

/-- Global DW Theorem 2.3 over characteristic-zero fields, including the independent
rational-function coefficient fields used in the frozen factor extraction.
This is an external proposition, not an asserted theorem or assumption. It is stronger
than the frozen `FactorDeterminantalSpanningInput`, whose scope is reduced pairs. -/
def GlobalFactorDeterminantalSpanningInput : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (k : Type) [Field k] [CharZero k] (a : Q.Vertex → ℕ),
    DeterminantalSpanning k a

section GlobalSpanning

/-- The opposite finite acyclic quiver, with the reversed bounded height. -/
def factorOppositeQuiver (Q : FiniteAcyclicQuiver) : FiniteAcyclicQuiver where
  Vertex := Q.Vertexᵒᵖ
  quiver := inferInstance
  vertices := inferInstance
  arrows := inferInstance
  height i := Finset.univ.sup Q.height - Q.height i.unop
  increasing := Reduction.isAcyclicBy_opposite Q.increasing

/-- The new acyclic comparison theorem supplies every fixed-dimension span from
ordinary global determinantal spanning. No separate comparison input is needed. -/
theorem factorFixedDimensionSpanningInput_of_globalSpanning
    (hDS : GlobalFactorDeterminantalSpanningInput) : FactorFixedDimensionSpanningInput := by
  intro Q
  exact ⟨Reduction.sourceDeterminantalSpanningInput_of_acyclic Q.increasing (hDS Q ℂ),
    Reduction.targetDeterminantalSpanningInput_of_acyclic Q.increasing
      (hDS (factorOppositeQuiver Q) ℂ)⟩

/-- Global DW spanning also supplies all four clauses of the frozen factor input. -/
theorem factorDeterminantalSpanningInput_of_globalSpanning
    (hDS : GlobalFactorDeterminantalSpanningInput) : FactorDeterminantalSpanningInput := by
  intro p _ τ
  obtain ⟨hS, hT⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDS p.quiver
  have hw : Reduction.coordLeftEulerWeight p.source = eulerWeightLeft p.source := by
    classical
    ext v
    exact Reduction.coordLeftEulerWeight_eq_eulerForm _ _
  refine ⟨(hS p.source p.target τ).symm, ?_,
    hDS p.quiver (TargetFunctionField p.target) p.source, ?_⟩
  · change Submodule.span ℂ (Set.range fun A ↦ Reduction.schofieldPolyRight τ A) = _
    rw [← hw]
    exact (hT p.source p.target τ).symm
  · exact Reduction.leftWeightEffectivityInput_of_determinantalSpanning_opposite
      (hDS (factorOppositeQuiver p.quiver) (TargetFunctionField p.source)
        (fun i ↦ p.target i.unop))

/-- Under global DW spanning the entire split-rank input is proved. -/
theorem factorSplitRankInput_of_globalSpanning (hDS : GlobalFactorDeterminantalSpanningInput) :
    FactorSplitRankInput :=
  factorSplitRankInput_of_fixedSpans (factorFixedDimensionSpanningInput_of_globalSpanning hDS)

/-- Factor-group decomposition with only global DW spanning as an external input.
No split-rank, tensor, reciprocity, or supported-comparison proposition remains. -/
theorem factorGroupDecomposition_of_globalDeterminantalSpanning
    (hDS : GlobalFactorDeterminantalSpanningInput) : FactorGroupDecompositionInput :=
  factorGroupDecomposition_of_spanning_and_splitRank
    (factorDeterminantalSpanningInput_of_globalSpanning hDS)
    (factorSplitRankInput_of_globalSpanning hDS)

end GlobalSpanning

end StretchedLRFiniteness.Skeleton
