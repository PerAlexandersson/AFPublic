/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourceBound
public import AFPublic.StretchedLRFiniteness.Skeleton.DeterminantCover
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.EquivariantSlice
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TransverseSlice
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexEmbedding
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.AffineExtension
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Testing generic source survival after an abstract complex embedding -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

private theorem map_chart_nat (τ : AIdx a b ≃ VIdx a b)
    (φ : TwoSourceField a →+* ℂ) (U : CoordRep ℂ Q.Vertex a)
    (hU : ∀ i, ∃ n : ℕ, (n : ℂ) = arrowCoords a a ℂ U i) :
    map φ (genericChartValue τ U) = targetDeterminant τ U := by
  let ψ : MvPolynomial (RepVar b) ℂ →+* MvPolynomial (RepVar b) ℂ :=
    (map φ).comp (genericOuter.comp C)
  have hx (j : RepVar b) : ψ (X j) = X j := by
    simp [ψ, genericOuter, genericRight]
  change ψ (targetDeterminant τ U) = _
  rw [targetDeterminant, map_eval₂Hom]
  apply eval₂Hom_congr
  · exact RingHom.ext_int _ _
  · funext i
    rcases i with i | j
    · obtain ⟨n, hn⟩ := hU i
      change ψ (C (arrowCoords a a ℂ U i)) = C (arrowCoords a a ℂ U i)
      rw [← hn, map_natCast, map_natCast]
    · exact hx j
  · rfl

/-- Every embedding of the two-source field gives a polynomial cover
of the same semistable locus whenever the original charts cover the ray. -/
theorem exists_map_genericChartValue (τ : AIdx a b ≃ VIdx a b)
    (m : ℕ) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hc : CoversRay τm (eulerWeightLeft a)) (φ : TwoSourceField (m • a) →+* ℂ)
    (B : CoordRep ℂ Q.Vertex b) (hb : IsSemistable (eulerWeightLeft a) B) :
    ∃ U, aeval (arrowCoords b b ℂ B) (map φ (genericChartValue τm U)) ≠ 0 := by
  obtain ⟨V, hv⟩ := (hc _).mp ((mem_eulerRay_iff_semistable τ B).mpr hb)
  by_contra! h
  have he : schofieldPolyLeft τm B = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    let U : CoordRep ℂ Q.Vertex (m • a) := (arrowCoords _ _ ℂ).symm x
    have hu : arrowCoords _ _ ℂ U = x := LinearEquiv.apply_symm_apply _ _
    have hn (i) : ∃ n : ℕ, (n : ℂ) = arrowCoords _ _ ℂ U i := by
      rw [hu]
      exact hx i (Set.mem_univ _)
    have hz := h U
    rw [map_chart_nat τm φ U hn, aeval_eq_eval] at hz
    rw [← hu, eval_schofieldPolyLeft, ← Reduction.eval_schofieldPolyRight, map_zero]
    exact hz
  apply hv
  change eval (arrowCoords b b ℂ B) (Reduction.schofieldPolyRight τm V) = 0
  rw [Reduction.eval_schofieldPolyRight, ← eval_schofieldPolyLeft, he, map_zero]

private theorem nonboundary_map {k K σ I : Type} [Field k] [Field K]
    [Fintype I] [DecidableEq I] (φ : k →+* K)
    (A B T : Matrix I I (MvPolynomial σ k))
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : IsRelPrime A.det B.det)
    (ht : ¬ ∃ U V, T = A * U + V * B) :
    ¬ ∃ U V, (map φ).mapMatrix T =
      (map φ).mapMatrix A * U + V * (map φ).mapMatrix B := by
  let ψ := map (σ := σ) φ
  have hn (M : Matrix I I (MvPolynomial σ k)) (hm : M.det ≠ 0) :
      (ψ.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_injective φ φ.injective).ne hm |>.trans_eq (map_zero _)
  have hc' : IsRelPrime (ψ.mapMatrix A).det (ψ.mapMatrix B).det := by
    rw [← RingHom.map_det, ← RingHom.map_det]
    exact isRelPrime_map_of_field φ ha hc
  intro h
  have he := (Matrix.double_adjugate_mem_pair_iff _ _ (hn A ha) (hn B hb) hc'
    (ψ.mapMatrix T)).mpr h
  apply ht
  apply (Matrix.double_adjugate_mem_pair_iff _ _ ha hb hc _).mp
  intro i j
  apply (map_mem_pair_iff φ _ _ _).mp
  have he' : ψ.mapMatrix (A.adjugate * T * B.adjugate) =
      (ψ.mapMatrix A).adjugate * ψ.mapMatrix T * (ψ.mapMatrix B).adjugate := by
    rw [map_mul, map_mul, RingHom.map_adjugate, RingHom.map_adjugate]
  specialize he i j
  rw [← he', ← RingHom.map_det, ← RingHom.map_det] at he
  exact he

open Classical in
/-- The outstanding gauge and chart data for one pair of complex matrices. -/
structure ComplexChartData (χ : Q.Vertex → ℤ)
    (M N T : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop where
  equations : ∀ u : GaugeGroup ℂ Q.Vertex (fun i => Fin (b i) → ℂ),
    polynomialGaugePullback b u M.det ∈ Ideal.span {M.det, N.det} ∧
    polynomialGaugePullback b u N.det ∈ Ideal.span {M.det, N.det}
  entries : ∀ (u : GaugeGroup ℂ Q.Vertex (fun i => Fin (b i) → ℂ)) i,
    polynomialGaugePullback b u (pairNumerators M N T i) ∈
      Ideal.span (Set.range (pairNumerators M N T))
  charts : ∀ A : CoordRep ℂ Q.Vertex b, ¬ IsSemistable χ A →
    ∀ E : MaximalSlopeSubrep χ A,
      Nonempty (PairResidueChart M.det N.det (pairNumerators M N T) E)

open Classical in
/-- A complex chart calculation at a single field embedding suffices for
survival over the original function field. -/
theorem survivesOnChart_of_complex (τ : AIdx a b ≃ VIdx a b)
    (m : ℕ) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hc : CoversRay τm (eulerWeightLeft a)) (φ : TwoSourceField (m • a) →+* ℂ)
    (M N T : Matrix (AIdx (m • a) b) (AIdx (m • a) b) (TwoSourceRing (m • a) b))
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hr : IsRelPrime M.det N.det)
    (ht : ¬ ∃ U V, T = M * U + V * N)
    (hd : ComplexChartData (eulerWeightLeft a) ((map φ).mapMatrix M)
      ((map φ).mapMatrix N) ((map φ).mapMatrix T)) : SurvivesOnChart τm M N T := by
  let ψ := map (σ := RepVar b) φ
  have hne (P : Matrix (AIdx (m • a) b) (AIdx (m • a) b) (TwoSourceRing (m • a) b))
      (hp : P.det ≠ 0) : (ψ.mapMatrix P).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => hp (map_injective φ φ.injective (h.trans (map_zero _).symm))
  have hr' : IsRelPrime (ψ.mapMatrix M).det (ψ.mapMatrix N).det := by
    rw [← RingHom.map_det, ← RingHom.map_det]
    exact isRelPrime_map_of_field φ hM hr
  obtain ⟨U, hu, hs⟩ := exists_chart_of_nonboundary _ _ _ (hne M hM) (hne N hN) hr'
    hd.equations hd.entries hd.charts (fun U => ψ (genericChartValue τm U))
    (exists_map_genericChartValue τ m τm hc φ) (nonboundary_map φ M N T hM hN hr ht)
  refine ⟨U, fun h => hu (by rw [genericChartValue, h, map_zero, map_zero, map_zero]), ?_⟩
  rintro ⟨n, S, L, he⟩
  apply hs
  refine ⟨n, ψ.mapMatrix S, ψ.mapMatrix L, ?_⟩
  have he' := congrArg ψ.mapMatrix he
  rw [map_add, map_mul, map_mul] at he'
  rw [← he']
  ext i j
  simp [ψ]

open Quiver.RepSpace.Reduction

/-- Extend the source coordinates along an arbitrary embedding into ℂ. -/
@[expose] noncomputable def embeddedSource {k : Type} [Field k] (φ : k →+* ℂ)
    (U : CoordRep k Q.Vertex a) : CoordRep ℂ Q.Vertex a :=
  (arrowCoords a a ℂ).symm (φ ∘ arrowCoords a a k U)

open Classical in
/-- Extending the coefficients of a Schofield matrix extends its fixed source. -/
theorem map_right_matrix {k : Type} [Field k] (φ : k →+* ℂ)
    (τ : AIdx a b ≃ VIdx a b) (U : CoordRep k Q.Vertex a) :
    (map φ).mapMatrix (rightSchofieldMatrix τ U) =
      rightSchofieldMatrix τ (embeddedSource φ U) := by
  have he : (map φ).comp (rightSpecialization (b := b) U) =
      rightSpecialization (b := b) (embeddedSource φ U) := by
    apply ringHom_ext
    · intro c
      simp [rightSpecialization]
    · rintro (i | j) <;> simp [rightSpecialization, embeddedSource]
  apply Matrix.ext
  intro i j
  exact DFunLike.congr_fun he _

open Classical in
private theorem map_extension_block {k : Type} [Field k] (φ : k →+* ℂ)
    (τ : AIdx a b ≃ VIdx a b) (ξ : CoordRep k Q.Vertex a) :
    (map φ).mapMatrix (sourceExtensionBlock τ ξ) =
      sourceExtensionBlock τ (embeddedSource φ ξ) := by
  have he {K : Type} [Field K] (U : CoordRep K Q.Vertex a) :
      sourceExtensionBlock τ U =
        (rightSchofieldMatrix τ U).map (fun p => C (constantCoeff p)) := by
    have hh := eval_rightSchofieldMatrix τ U 0
    rw [show arrowCoords b b K (0 : CoordRep K Q.Vertex b) = 0 from map_zero _] at hh
    change ((diffMatrix U (0 : CoordRep K Q.Vertex b)).submatrix id τ).map C = _
    rw [← hh]
    apply Matrix.ext
    intro i j
    simp
  rw [he, he, ← map_right_matrix]
  apply Matrix.ext
  intro i j
  simp

open Classical in
/-- Uniform transverse chart calculations on the concrete complex
Schofield matrices at a given scale. -/
@[expose] def SourceChartData (τ : AIdx a b ≃ VIdx a b) (χ : Q.Vertex → ℤ) : Prop :=
  ∀ U V ξ : CoordRep ℂ Q.Vertex a,
    let M := rightSchofieldMatrix τ U
    let N := rightSchofieldMatrix τ V
    let T := sourceExtensionBlock τ ξ
    ∀ A : CoordRep ℂ Q.Vertex b, ¬ IsSemistable χ A →
      ∀ E : MaximalSlopeSubrep χ A,
        Nonempty (PairResidueChart M.det N.det (pairNumerators M N T) E)

open Classical in
/-- The gauge conditions are automatic for the Schofield matrices and
the extension block, even if a determinant vanishes identically. -/
theorem SourceChartData.complexChartData {τ : AIdx a b ≃ VIdx a b} {χ : Q.Vertex → ℤ}
    (hd : SourceChartData τ χ) (U V ξ : CoordRep ℂ Q.Vertex a) :
    ComplexChartData χ (rightSchofieldMatrix τ U) (rightSchofieldMatrix τ V)
      (sourceExtensionBlock τ ξ) := by
  refine ⟨?_, ?_, hd U V ξ⟩
  · intro u
    obtain ⟨L, R, he, _⟩ := sourceExtension_gauge τ u
    have h (W : CoordRep ℂ Q.Vertex a) :
        (rightSchofieldMatrix τ W).det ∣ polynomialGaugePullback b u
          (rightSchofieldMatrix τ W).det := by
      change _ ∣ (polynomialGaugePullback b u).toRingHom _
      rw [RingHom.map_det, he, Matrix.det_mul, Matrix.det_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact ⟨Ideal.mem_of_dvd _ (h U) (Ideal.subset_span (by simp)),
      Ideal.mem_of_dvd _ (h V) (Ideal.subset_span (by simp))⟩
  · intro u i
    obtain ⟨L, R, he, ht⟩ := sourceExtension_gauge τ u
    exact pairNumerators_map_mem (polynomialGaugePullback b u).toRingHom _ _ _ _ _ _ L R
      (he U) (he V) (ht ξ) i

open Classical in
/-- Coprime generic equations and a sincere target suffice on a ray cover. -/
theorem survival_of_coprime (τ : AIdx a b ≃ VIdx a b)
    (ht : Sincere b) (m : ℕ) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hc : CoversRay τm (eulerWeightLeft a)) (hd : SourceChartData τm (eulerWeightLeft a))
    (hpair : let A := genericSourceMatrix τm Sum.inl
             let B := genericSourceMatrix τm Sum.inr
             A.det ≠ 0 ∧ B.det ≠ 0 ∧ IsRelPrime A.det B.det) :
    SourceExtSurvival τm := by
  obtain ⟨φ⟩ := nonempty_fractionRing_to_complex (RepVar (m • a) ⊕ RepVar (m • a))
  have hs (ι κ : RepVar (m • a) → RepVar (m • a) ⊕ RepVar (m • a))
      (hM : (genericSourceMatrix τm ι).det ≠ 0) (hN : (genericSourceMatrix τm κ).det ≠ 0)
      (hr : IsRelPrime (genericSourceMatrix τm ι).det (genericSourceMatrix τm κ).det)
      (ξ : CoordRep (TwoSourceField (m • a)) Q.Vertex (m • a))
      (hξ : ξ ∉ LinearMap.range (homDifferential (sourcePoint _ ι) (sourcePoint _ κ))) :
      SurvivesOnChart τm (genericSourceMatrix τm ι) (genericSourceMatrix τm κ)
        (sourceExtensionBlock τm ξ) := by
    apply survivesOnChart_of_complex τ m τm hc φ _ _ _ hM hN hr
    · rintro ⟨S, T, he⟩
      rw [genericSourceMatrix_eq, genericSourceMatrix_eq] at he
      exact hξ (Spanning.sourceExtensionBlock_reflects_boundary (height := Q.height)
        (fun i j e => Q.increasing i j ⟨e⟩) ht τm _ _ ξ S T he)
    · rw [genericSourceMatrix_eq, genericSourceMatrix_eq,
        map_right_matrix, map_right_matrix, map_extension_block]
      exact hd.complexChartData _ _ _
  obtain ⟨ha, hb, hr⟩ := hpair
  exact ⟨hs _ _ ha hb hr, hs _ _ hb ha hr.symm⟩

open Classical in
/-- Reduction of both orientations of generic survival to concrete complex
matrix identities and transverse charts. The algebraic closure of the
two-source field is used only to obtain a field embedding. -/
theorem sourceExtSurvival_of_complexChartData (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hc : CoversRay τm (eulerWeightLeft a)) (hd : SourceChartData τm (eulerWeightLeft a)) :
    SourceExtSurvival τm :=
  survival_of_coprime τ hp.2.2.1 m τm hc hd (genericSourceMatrix_pair τ hp m hm τm)

/-- One slice per unstable target supplies the chart data for all source
matrices and extension blocks simultaneously. -/
theorem sourceChartData_of_equivariantSlice (τ : AIdx a b ≃ VIdx a b) {χ : Q.Vertex → ℤ}
    (h : ∀ A : CoordRep ℂ Q.Vertex b, ¬ IsSemistable χ A →
      ∀ E : MaximalSlopeSubrep χ A, Nonempty (EquivariantSlice a E)) :
    SourceChartData τ χ := by
  intro U V ξ _ _ _ A hu E
  obtain ⟨D⟩ := h A hu E
  exact D.nonempty_pairResidueChart τ U V ξ

/-- Every positive scale admits transverse charts at all unstable targets. -/
theorem sourceChartData_nsmul (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    SourceChartData τm (eulerWeightLeft a) := by
  apply sourceChartData_of_equivariantSlice
  intro A hu E
  apply Subrep.VertexSplitting.exists_equivariantSlice
  have hd : 0 < E.subrep.slopeDegree (eulerWeightLeft a) := by
    rw [E.degree_eq]
    exact mul_pos (E.positive_of_unstable hu) (by exact_mod_cast E.size_pos)
  rw [Reduction.coordLeftEulerWeight_nsmul, Reduction.weight_nsmul_character]
  apply mul_pos (by exact_mod_cast hm)
  unfold Subrep.slopeDegree at hd
  exact_mod_cast hd

/-- At every covering scale the two generic extension classes survive
in both orientations, with no restriction on the coefficient. -/
theorem sourceExtSurvival_of_cover (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) (hc : CoversRay τm (eulerWeightLeft a)) :
    SourceExtSurvival τm :=
  sourceExtSurvival_of_complexChartData τ hp m hm τm hc (sourceChartData_nsmul m hm τm)

/-- On the irreducible branch no squarefreeness of either linear system is needed. -/
theorem sourceExtSurvival_of_irreducible_cover (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : Sincere b) (ht : PrimitiveDimension b)
    (hi : Irreducible (determinantPolynomial τ)) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) (hc : CoversRay τm (eulerWeightLeft a)) :
    SourceExtSurvival τm :=
  survival_of_coprime τ hb m τm hc (sourceChartData_nsmul m hm τm)
    (genericSourceMatrix_pair_of_irreducible τ ha ht hi m hm τm)

theorem source_degree_trace_bound_large (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : ∑ i, b i ^ 2 / 4 < m) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) + 2 * (circ ℂ (m • a) b : ℤ) ≤
      (circ ℂ ((2 * m) • a) b : ℤ) + 1 := by
  obtain ⟨τm⟩ := Reduction.exists_schofieldIndex_nsmul hp.1.1.1 m
  have hm' : 0 < m := (Nat.zero_le _).trans_lt hm
  exact source_degree_trace_bound τ hp.1.2.2.2.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1 hirr m hm' τm
    (sourceExtSurvival_of_cover τ hp m hm' τm (coversRay_of_large_level m hm τm))

end StretchedLRFiniteness.Skeleton
