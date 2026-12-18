/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourceBound
public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateDetector
public import AFPublic.StretchedLRFiniteness.Skeleton.RadicalDetector
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.RayOpen
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
public import AFPublic.StretchedLRFiniteness.Skeleton.ComplexSourceChart
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # A single detector for the reducible incidence -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- An opposite block with polynomial entries in the target variables. -/
abbrev OppositeBlock (a b : Q.Vertex → ℕ) :=
  Matrix (AIdx a b) (AIdx a b) (TwoSourceRing a b)

open Classical in
/-- Contract the double adjugate against an arbitrary opposite matrix. -/
@[expose] def oppositeTrace (τ : AIdx a b ≃ VIdx a b) (G : OppositeBlock a b) :
    CoordRep (TwoSourceField a) Q.Vertex a →ₗ[TwoSourceField a] TwoSourceRing a b where
  toFun ξ := Matrix.trace ((genericSourceMatrix τ Sum.inl).adjugate * sourceExtensionBlock τ ξ *
    (genericSourceMatrix τ Sum.inr).adjugate * G)
  map_add' ξ ζ := by simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c ξ := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

open Classical in
/-- Matrix units belong to the localized span on every component. -/
@[expose] def SpansOppositeBlocks (τ : AIdx a b ≃ VIdx a b)
    (D : Submodule (TwoSourceField a) (OppositeBlock a b)) : Prop :=
  ∀ P ∈ (genericSourceIdeal τ).minimalPrimes, ∀ i j, ∃ d ∉ P,
    d • Matrix.single i j 1 ∈ Submodule.span (TwoSourceRing a b) (D : Set (OppositeBlock a b))

open Classical in
/-- One polynomial opposite matrix detects all nonboundaries, without any
requirement that the two source extension spaces meet the same components. -/
theorem exists_oppositeTrace_detector (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep ℂ Q.Vertex a) (hu : targetDeterminant τ U ≠ 0)
    (hg : characterGcdOne b (eulerWeightLeft a))
    (hs : SourceExtSurvival τ) (D : Submodule (TwoSourceField a) (OppositeBlock a b))
    (hD : SpansOppositeBlocks τ D) :
    ∃ G ∈ D, ∀ ξ, ξ ∉ LinearMap.range (homDifferential (sourcePoint a Sum.inl)
        (sourcePoint a Sum.inr)) → oppositeTrace τ G ξ ∉ genericSourceIdeal τ := by
  have hr := genericSourceIdeal_isRadical_of_chart τ U hu
  let A := genericSourceMatrix τ Sum.inl
  let B := genericSourceMatrix τ Sum.inr
  have hle : Ideal.span {A.det, B.det} ≤ genericSourceIdeal τ :=
    fun x hx => (mem_genericSourceIdeal_iff τ U hu x).mpr ⟨0, by rwa [pow_zero, one_mul]⟩
  obtain ⟨G, hG, hd⟩ := Matrix.exists_trace_detector_of_radical A B _ D hr
    (hle (Ideal.subset_span (by simp))) (hle (Ideal.subset_span (by simp))) hD
  obtain ⟨ha, hb, hc⟩ := genericSourceMatrix_pair_of_gcdOne τ ⟨U, hu⟩ hg
  refine ⟨G, hG, fun ξ hξ => hd (sourceExtensionBlock τ ξ) ?_⟩
  obtain ⟨V, hv, hn⟩ := hs.1 ξ hξ
  by_contra! h
  exact hn ((Matrix.adjugate_mem_iff_pow_boundary A B ha hb hc _ _
    (mem_genericSourceIdeal_iff τ V hv) _).mp h)

/-- Matrices whose contractions all have the prescribed Euler weight.
It is enough to span using any subspace of these matrices. -/
@[expose] def traceWeightSpace (τ : AIdx a b ≃ VIdx a b) (n : ℕ) :
    Submodule (TwoSourceField a) (OppositeBlock a b) where
  carrier := {G | ∀ ξ, oppositeTrace τ G ξ ∈
    semiInvariants (TwoSourceField a) b (n • eulerWeightLeft a)}
  zero_mem' := by
    intro ξ
    simp [oppositeTrace]
  add_mem' := by
    intro G G' h h' ξ
    simpa only [oppositeTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.trace_add]
      using Submodule.add_mem _ (h ξ) (h' ξ)
  smul_mem' := by
    intro c G h ξ
    simpa only [oppositeTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.trace_smul]
      using Submodule.smul_mem _ c (h ξ)

private theorem quotient_bound {k E S : Type} [Field k] [AddCommGroup E] [AddCommGroup S]
    [Module k E] [Module k S] [FiniteDimensional k E] [FiniteDimensional k S]
    (T : E →ₗ[k] S) (V : Submodule k E) (h : LinearMap.ker T ≤ V) :
    Module.finrank k (E ⧸ V) ≤ Module.finrank k S := by
  have := T.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono h
  have := V.finrank_quotient_add_finrank
  have := Submodule.finrank_le (LinearMap.range T)
  lia

theorem source_degree_le_of_trace_span (ha : Sincere a) (hb : Sincere b)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (τ : AIdx (m • a) b ≃ VIdx (m • a) b)
    (U : CoordRep ℂ Q.Vertex (m • a)) (hu : targetDeterminant τ U ≠ 0)
    (hg : characterGcdOne b (eulerWeightLeft (m • a)))
    (hs : SourceExtSurvival τ) (hd : SpansOppositeBlocks τ (traceWeightSpace τ n)) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) ≤ (circ ℂ ((n * m) • a) b : ℤ) := by
  classical
  obtain ⟨G, hG, hdet⟩ := exists_oppositeTrace_detector τ U hu hg hs _ hd
  let V := sourcePoint (m • a) Sum.inl
  let W := sourcePoint (m • a) Sum.inr
  let K := TwoSourceField (m • a)
  let S := semiInvariants K b (n • eulerWeightLeft (m • a))
  have hS : FiniteDimensional K S :=
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := K) b Q.increasing).finiteDimensional _
  let T := (oppositeTrace τ G).codRestrict S hG
  have hker : LinearMap.ker T ≤ LinearMap.range (homDifferential V W) := by
    intro ξ hξ
    by_contra hn
    apply hdet ξ hn
    have hz : oppositeTrace τ G ξ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hξ)
    rw [hz]
    exact Ideal.zero_mem _
  have he : Module.finrank K (extSpace V W) ≤ Module.finrank K S :=
    quotient_bound T _ hker
  have ht := twoSource_target_finrank τ (fun i => Nat.mul_pos hm (ha i)) hb n hn
  rw [← mul_smul] at ht
  have hw : Module.finrank K S = circ ℂ ((n * m) • a) b := by
    unfold S
    rw [eulerWeightLeft_eq_coordLeftEulerWeight]
    exact ht
  rw [hw] at he
  exact (scaled_ext_lower_bound a m V W).trans (by exact_mod_cast he)

/-- Extend a complex target polynomial to the two-source field. -/
@[expose] def targetBaseChange (a b : Q.Vertex → ℕ) :
    MvPolynomial (RepVar b) ℂ →+* TwoSourceRing a b :=
  MvPolynomial.genericOuter.comp MvPolynomial.C

open Classical in
/-- Spanning after clearing nonzero target polynomials suffices on
all components at once. No choice of generic source points is needed. -/
theorem spansOppositeBlocks_of_target_denominators (τ : AIdx a b ≃ VIdx a b)
    (D : Submodule (TwoSourceField a) (OppositeBlock a b))
    (h : ∀ i j, ∃ d : MvPolynomial (RepVar b) ℂ, d ≠ 0 ∧
      targetBaseChange a b d • Matrix.single i j 1 ∈
        Submodule.span (TwoSourceRing a b) (D : Set (OppositeBlock a b))) :
    SpansOppositeBlocks τ D := by
  intro P hp i j
  obtain ⟨d, hd, he⟩ := h i j
  exact ⟨_, MvPolynomial.genericOuter_C_notMem_minimalPrime (sourceEquation τ) hp hd, he⟩

/-- On the reduced branch at a covering scale, only the bounded weight
spanning problem remains. There is no irreducibility condition. -/
theorem source_degree_le_of_cover_and_trace_span (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) (hc : CoversRay τm (eulerWeightLeft a))
    (hd : SpansOppositeBlocks τm (traceWeightSpace τm n)) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) ≤ (circ ℂ ((n * m) • a) b : ℤ) := by
  obtain ⟨U, hu⟩ := exists_chart_of_geometric_ne_zero τm
    (geometric_determinant_squarefree_nsmul τ hp m hm τm).ne_zero
  exact source_degree_le_of_trace_span hp.2.1 hp.2.2.1 m n hm hn τm U hu
    (scaled_gcdOne _ hp m hm).2
    (sourceExtSurvival_of_cover τ hp m hm τm hc) hd

open Classical in
/-- It suffices to realize every matrix unit at one complex target.
The same nonzero determinant then clears the denominators at every
minimal prime of the generic incidence. -/
theorem spansOppositeBlocks_of_one_target (τ : AIdx a b ≃ VIdx a b)
    (D : Submodule (TwoSourceField a) (OppositeBlock a b)) (y : RepVar b → ℂ)
    (h : ∀ i j, ∃ G : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ),
      G.map (targetBaseChange a b) ∈ D ∧ G.map (MvPolynomial.eval y) = Matrix.single i j 1) :
    SpansOppositeBlocks τ D := by
  choose G hG hE using h
  let F (p : AIdx a b × AIdx a b) := G p.1 p.2
  let T := Matrix.of fun p q : AIdx a b × AIdx a b => F p q.1 q.2
  have he : (MvPolynomial.eval y).mapMatrix T = 1 := by
    ext p q
    change (F p).map (MvPolynomial.eval y) q.1 q.2 = _
    simp only [show (F p).map (MvPolynomial.eval y) = Matrix.single p.1 p.2 1 from hE _ _,
      Matrix.single_apply, Matrix.one_apply, Prod.ext_iff]
  have hn : T.det ≠ 0 := by
    intro hz
    have hh := (MvPolynomial.eval y).map_det T
    rw [hz, map_zero, he, Matrix.det_one] at hh
    exact zero_ne_one hh
  apply spansOppositeBlocks_of_target_denominators
  intro i j
  exact ⟨T.det, hn, Matrix.det_smul_single_mem_span (targetBaseChange a b) F _
    (fun p => Submodule.subset_span (hG p.1 p.2)) i j⟩

/-- A ray cover of a positive pair contains a nonempty determinant chart. -/
theorem exists_chart_of_cover (hp : IsPositivePair a b)
    {m : ℕ} (τ : AIdx (m • a) b ≃ VIdx (m • a) b) (hc : CoversRay τ (eulerWeightLeft a)) :
    ∃ U, targetDeterminant τ U ≠ 0 := by
  let τ₀ := positivePairIndexing hp
  obtain ⟨V, hv⟩ := exists_nonzero_targetDeterminant τ₀ hp
  let p : PrimeSpectrum (MvPolynomial (RepVar b) ℂ) := ⟨⊥, inferInstance⟩
  have hp₀ : p ∈ Moduli.rayOpen (k := ℂ) b (eulerWeightLeft a) := by
    rw [Moduli.mem_rayOpen_iff]
    refine ⟨1, Nat.one_pos, targetDeterminant τ₀ V, ?_, hv⟩
    rw [one_smul, ← complete_target_span τ₀]
    exact Submodule.subset_span ⟨V, rfl⟩
  exact (hc p).mp hp₀

/-- Without reducedness, a gcd-one target system suffices
for the same estimate at a covering scale. -/
theorem source_degree_le_of_gcdOne_trace_span (hp : IsPositivePair a b)
    (ha : Sincere a) (hb : Sincere b) (hg : characterGcdOne b (eulerWeightLeft a))
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (τ : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hc : CoversRay τ (eulerWeightLeft a))
    (hd : SpansOppositeBlocks τ (traceWeightSpace τ n)) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) ≤ (circ ℂ ((n * m) • a) b : ℤ) := by
  obtain ⟨U, hu⟩ := exists_chart_of_cover hp τ hc
  have hgm := targetGcdOne_nsmul hg m
  have hs := survival_of_coprime (positivePairIndexing hp) hb m τ hc
    (sourceChartData_nsmul m hm τ) (genericSourceMatrix_pair_of_gcdOne τ ⟨U, hu⟩ hgm)
  exact source_degree_le_of_trace_span ha hb m n hm hn τ U hu hgm hs hd

/-- A uniformly bounded spanning weight gives uniform degree transfer
at a fixed covering level, even on reducible incidence. -/
theorem source_bound_of_bounded_trace_span {k : ℕ} (hk : 1 ≤ k) (d m N : ℕ) (hm : 0 < m) :
    ∃ E : ℕ, ∀ p : Pair, p.IsStableNegative → p.coeff = k → p.targetDegree ≤ d →
      Sincere p.source → Sincere p.target → HasLRSubpairRealizations p →
      characterGcdOne p.target (eulerWeightLeft p.source) →
      ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) →
        ∀ n : ℕ, 0 < n → n ≤ N → SpansOppositeBlocks τ (traceWeightSpace τ n) →
          p.sourceDegree ≤ E := by
  obtain ⟨C, hC⟩ := uniform_lrStretch_growth hk d
  refine ⟨C * (N * m) ^ d + 1, ?_⟩
  intro p hp hpk ht ha hb hLR hg τ hc n hn hN hd
  obtain ⟨lam, μ, ν, hv, hl, hf⟩ := exists_reciprocal_stretch p hp hpk hLR ht
  have hh := Nat.mul_pos hn hm
  have hu := hC lam μ ν hv hl (n * m) hh
  rw [hf _ hh] at hu
  have hu' := hu.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right m hN) d))
  have hs := source_degree_le_of_gcdOne_trace_span hp.1 ha hb hg m n hm hn τ hc hd
  have h₁ : 1 ≤ (m : ℤ) ^ 2 := by
    have : 0 < (m : ℤ) ^ 2 := by positivity
    lia
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hp.2.2.2.1.le)
  unfold Pair.sourceDegree
  lia

end StretchedLRFiniteness.Skeleton
