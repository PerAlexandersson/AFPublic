/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.RingTheory.Localization.FractionRing
public import AFPublic.Shared.FieldTheory.ChartField
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartBalanced
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartPartners
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The solution cover at arbitrary coefficient

For `factors-proposition-3` we use the graph chart for a subrepresentation
of dimension s with quotient of dimension t. Over a general ambient
representation the different graphs give mutually orthogonal evaluations
of the two systems of semi-invariants. In particular we can estimate the
number of partners directly by the coefficient.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem eval_det_coords (τ : AIdx s t ≃ VIdx s t)
    (u : RepVar s → K) (v : RepVar t → K) :
    aeval (Sum.elim u v) (determinantPolynomial τ) =
      schofieldDet τ ((arrowCoords s s K).symm u) ((arrowCoords t t K).symm v) := by
  let z := Sum.elim u v
  have he : (aeval (R := ℂ) z).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℂ)) =
      (aeval (R := ℤ) z).toRingHom := by
    apply ringHom_ext <;> simp
  have hz : coords ((arrowCoords s s K).symm u) ((arrowCoords t t K).symm v) = z := by
    change Sum.elim (arrowCoords s s K ((arrowCoords s s K).symm u))
      (arrowCoords t t K ((arrowCoords t t K).symm v)) = z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [schofieldDet_eq_aeval τ ((arrowCoords s s K).symm u) ((arrowCoords t t K).symm v), hz]
  exact DFunLike.congr_fun he (schofieldDetPoly s t τ)

/-- An orthogonal list of pairs whose diagonal Schofield determinants
are nonzero has length bounded by the circle coefficient. -/
theorem card_le_circ_of_diagonal {ι : Type} [Fintype ι] (τ : AIdx s t ≃ VIdx s t)
    (u : ι → RepVar s → K) (v : ι → RepVar t → K)
    (hd : ∀ i j, aeval (Sum.elim (u i) (v j)) (determinantPolynomial τ) ≠ 0 ↔ i = j) :
    Fintype.card ι ≤ circ ℂ s t := by
  classical
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, _⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDW Q
  obtain ⟨B, D, he⟩ := exists_evaluation_bases (determinantPolynomial τ)
    ((sourceEvaluationSpan_determinantPolynomial τ).trans (hl s t τ).symm) rfl
  let V := Fin (circ ℂ s t) → K
  let r (i : ι) : V := fun j ↦ aeval (u i) (B j).val
  let f (i : ι) : V →ₗ[K] K :=
    ∑ j, aeval (v i) (D j).val • LinearMap.proj j
  have h (i j) : f j (r i) ≠ 0 ↔ i = j := by
    rw [← hd, he]
    simp only [map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [f, r, LinearMap.sum_apply]
    have eq : ∑ l, aeval (v j) (D l).val * aeval (u i) (B l).val =
        ∑ l, aeval (u i) (B l).val * aeval (v j) (D l).val :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact iff_of_eq (congrArg (· ≠ 0) eq)
  have hi : LinearIndependent K r := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hz := congrArg (f i) hc
    rw [map_sum, Finset.sum_eq_single i, map_zero, map_smul, smul_eq_mul] at hz
    · exact (mul_eq_zero.mp hz).resolve_right ((h i i).mpr rfl)
    · intro j _ hj
      rw [map_smul, not_ne_iff.mp (mt (h j i).mp hj), smul_zero]
    · simp
  simpa [V] using hi.fintype_card_le_finrank

/-- The diagonal blocks of the chart over the ambient generic point are
perpendicular. -/
theorem chart_diagonal_ne_zero (τ : AIdx s t ≃ VIdx s t) (hp : IsPositivePair s t)
    (x : ChartVar s t → K) (hx : AlgebraicIndependent ℂ x) :
    aeval (Sum.elim (fun i ↦ x (.inr (.inl i))) (fun i ↦ x (.inr (.inr (.inl i)))))
      (determinantPolynomial τ) ≠ 0 := by
  let e : RepVar s ⊕ RepVar t → ChartVar s t :=
    Sum.elim (fun i ↦ .inr (.inl i)) (fun i ↦ .inr (.inr (.inl i)))
  have he : Function.Injective e := by
    rintro (i | i) (j | j) h <;> simp_all only [e, Sum.elim_inl, Sum.elim_inr,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq]
  have hw : x ∘ e = Sum.elim (fun i ↦ x (.inr (.inl i)))
      (fun i ↦ x (.inr (.inr (.inl i)))) := by
    funext l
    cases l <;> rfl
  rw [← hw]
  exact fun h ↦ determinantPolynomial_ne_zero_of_positive τ hp
    ((hx.comp e he).eq_zero_of_aeval_eq_zero _ h)

/-- Positivity implies dominance of the unframed solution chart. -/
theorem independent_chartMap_of_positive (hp : IsPositivePair s t)
    (x : ChartVar s t → K) (hx : AlgebraicIndependent ℂ x) :
    AlgebraicIndependent ℂ (chartMap x) := by
  have he := genericHom_sub_genericExt s t ℂ
  rw [hp.1, hp.2] at he
  have hext : genericExt s t ℂ = 0 := by lia
  have h := algebraicIndependent_chartPoly_of_generalSubrep s t ℂ
    ((generalSubrep_iff_genericExt_eq_zero s t ℂ).mpr hext)
  have hc : (aeval x : MvPolynomial (ChartVar s t) ℂ →ₐ[ℂ] K) ∘ chartPoly s t ℂ =
      chartMap x := funext (aeval_chartPoly x)
  rw [← hc]
  exact h.map' hx

/-- Distinct graphs in a general fiber of the solution map give an
orthogonal family, over any field extension of the complex numbers. -/
theorem card_le_circ_of_chartMap (hp : IsPositivePair s t)
    {r : RepVar (s + t) → K} (hr : AlgebraicIndependent ℂ r)
    {ι : Type} [Fintype ι] (x : ι → ChartVar s t → K) (hi : Function.Injective x)
    (hx : ∀ i, chartMap (x i) = r) : Fintype.card ι ≤ circ ℂ s t := by
  let τ := positivePairIndexing hp
  apply card_le_circ_of_diagonal τ (fun i j ↦ x i (.inr (.inl j)))
    (fun i j ↦ x i (.inr (.inr (.inl j))))
  intro i j
  constructor
  · intro hn
    by_contra h
    rw [eval_det_coords] at hn
    exact hn (cross_schofieldDet_eq_zero τ (x i) (x j) ((hx i).trans (hx j).symm)
      (mt (@hi i j) h))
  · rintro rfl
    exact chart_diagonal_ne_zero τ hp (x i) (independent_of_chartMap τ _ (by rwa [hx]))

/-- Finiteness and the cardinal bound hold for the entire geometric
fiber, including when the coordinates lie in a larger field. -/
theorem finite_chart_fiber (hp : IsPositivePair s t)
    {r : RepVar (s + t) → K} (hr : AlgebraicIndependent ℂ r) :
    let S := {x : ChartVar s t → K // chartMap x = r}
    Finite S ∧ Nat.card S ≤ circ ℂ s t := by
  intro S
  have hb {ι : Type} [Fintype ι] (e : ι ↪ S) : Fintype.card ι ≤ circ ℂ s t :=
    card_le_circ_of_chartMap hp hr (fun i ↦ (e i).val)
      (Subtype.val_injective.comp e.injective) (fun i ↦ (e i).property)
  have hf : Finite S := by
    by_contra! h
    have hu := hb ((Fin.valEmbedding (n := circ ℂ s t + 1)).trans (Infinite.natEmbedding S))
    rw [Fintype.card_fin] at hu
    lia
  let := Fintype.ofFinite S
  exact ⟨hf, (Nat.card_eq_fintype_card).trans_le (hb (Function.Embedding.refl S))⟩

open IntermediateField

/-- The different conjugates of the graph give distinct solutions of the
same equations over the algebraic closure. -/
theorem chart_conjugates (x : ChartVar s t → K) (ht : adjoin ℂ (Set.range x) = ⊤) :
    let F := adjoin ℂ (Set.range (chartMap x))
    let u := fun f : K →ₐ[F] AlgebraicClosure K ↦ f ∘ x
    Function.Injective u ∧ ∀ f, chartMap (u f) =
      algebraMap K (AlgebraicClosure K) ∘ chartMap x := by
  intro F
  let L := AlgebraicClosure K
  let e := IsScalarTower.toAlgHom ℂ K L
  let u (f : K →ₐ[F] L) := f ∘ x
  have hu : Function.Injective u := by
    intro f g he
    have hgen : adjoin F (Set.range x) = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℂ ht
    ext z
    have hz : z ∈ adjoin F (Set.range x) := hgen.symm ▸ IntermediateField.mem_top
    refine adjoin_induction F (motive := fun z _ ↦ f z = g z) ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      exact congrFun he i
    · intro a
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb]
    · intro a _ ha
      rw [map_inv₀, map_inv₀, ha]
    · intro a b _ _ ha hb
      rw [map_mul, map_mul, ha, hb]
  have hv (f : K →ₐ[F] L) : chartMap (u f) = e ∘ chartMap x := by
    funext j
    have hmem : chartMap x j ∈ F := subset_adjoin _ _ (Set.mem_range_self j)
    have hfix : f (chartMap x j) = e (chartMap x j) := by
      let z : F := ⟨_, hmem⟩
      exact (f.commutes z).trans (IsScalarTower.algebraMap_apply F K L z)
    rw [Function.comp_apply, ← hfix, ← aeval_chartPoly (k := F), ← aeval_chartPoly (k := F) x]
    rw [comp_aeval_apply]
    rfl
  exact ⟨hu, hv⟩

/-- Embeddings of the solution field over the ambient field give
distinct graphs over a common ambient point. -/
theorem chart_field_degree_le (hp : IsPositivePair s t)
    (x : ChartVar s t → K) (hx : AlgebraicIndependent ℂ x)
    (ht : adjoin ℂ (Set.range x) = ⊤) :
    let F := adjoin ℂ (Set.range (chartMap x))
    FiniteDimensional F K ∧ Module.finrank F K ≤ circ ℂ s t := by
  classical
  intro F
  have hr := independent_chartMap_of_positive hp x hx
  have hfin : FiniteDimensional F K := finiteDimensional_adjoin_of_card x (chartMap x) ht hr
    (card_chartVar_eq (positivePairIndexing hp))
  refine ⟨hfin, ?_⟩
  let L := AlgebraicClosure K
  let e := IsScalarTower.toAlgHom ℂ K L
  let u (f : K →ₐ[F] L) := f ∘ x
  obtain ⟨hu, hv⟩ := chart_conjugates x ht
  let := Fintype.ofFinite (K →ₐ[F] L)
  rw [← natCard_algHom_algebraicClosure_eq_finrank F, Nat.card_eq_fintype_card]
  exact card_le_circ_of_chartMap hp (hr.map' e.injective) u hu hv

variable (s t) in
/-- The generic solution field, generated by the graph and triangular blocks. -/
abbrev SolutionField := FractionRing (MvPolynomial (ChartVar s t) ℂ)

variable (s t) in
/-- The generic solution in the graph chart. -/
@[expose] noncomputable def solutionPoint : ChartVar s t → SolutionField s t :=
  algebraMap (MvPolynomial (ChartVar s t) ℂ) _ ∘ X

theorem solutionPoint_generates :
    AlgebraicIndependent ℂ (solutionPoint s t) ∧
      adjoin ℂ (Set.range (solutionPoint s t)) = ⊤ := by
  let R := MvPolynomial (ChartVar s t) ℂ
  let F := SolutionField s t
  refine ⟨(algebraicIndependent_X _ ℂ).map' (f := IsScalarTower.toAlgHom ℂ R F)
    (IsFractionRing.injective R F), ?_⟩
  let T := adjoin ℂ (Set.range (solutionPoint s t))
  have hmem (q : R) : algebraMap R F q ∈ T := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R F]
      exact T.algebraMap_mem a
    | add q r hq hr =>
      rw [map_add]
      exact T.add_mem hq hr
    | mul_X q i hq =>
      rw [map_mul]
      exact T.mul_mem hq (subset_adjoin ℂ _ ⟨i, rfl⟩)
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
  exact T.div_mem (hmem a) (hmem b)

/-- The actual generic extension is finite of degree between one and
the circle coefficient. -/
theorem solutionField_degree (hp : IsPositivePair s t) :
    let F := adjoin ℂ (Set.range (chartMap (solutionPoint s t)))
    FiniteDimensional F (SolutionField s t) ∧
      0 < Module.finrank F (SolutionField s t) ∧
      Module.finrank F (SolutionField s t) ≤ circ ℂ s t := by
  intro F
  obtain ⟨hi, ht⟩ := solutionPoint_generates (s := s) (t := t)
  obtain ⟨hfin, hd⟩ := chart_field_degree_le hp _ hi ht
  exact ⟨hfin, Module.finrank_pos, hd⟩

end StretchedLRFiniteness.Skeleton
