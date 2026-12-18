/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OppositeGeneration
import AFPublic.StretchedLRFiniteness.Skeleton.TraceScalarExtension
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.StretchedLRFiniteness.Skeleton.OppositeBlockUnit
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.PositiveLRTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Twisted opposite matrices give trace sections -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

open Classical in
/-- The extra twist adds to the weight from the two determinants. -/
theorem trace_mem_of_covariance (τ : AIdx a b ≃ VIdx a b)
    (G : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) (n : ℕ)
    (hg : ∀ (W : CoordRep ℂ Q.Vertex b)
      (g : GaugeGroup ℂ Q.Vertex (fun i => Fin (b i) → ℂ)) F,
      let e := (vertexCoords a b ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ τ)
      let f := arrowCoords a b ℂ
      let P := fun Z : CoordRep ℂ Q.Vertex b => G.map (eval (arrowCoords b b ℂ Z))
      f.symm ((P (g • W)).mulVec (e (familyChange 1 g F))) =
        χ_right a g ^ n • arrowChange 1 g (f.symm ((P W).mulVec (e F))))
    (U V ξ : CoordRep ℂ Q.Vertex a) :
    Matrix.trace ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ ξ *
      (rightSchofieldMatrix τ V).adjugate * G) ∈
        semiInvariants ℂ b ((n + 2) • eulerWeightLeft a) := by
  intro g
  apply MvPolynomial.funext
  intro x
  let W : CoordRep ℂ Q.Vertex b := (arrowCoords b b ℂ).symm x
  have hx : arrowCoords b b ℂ W = x := LinearEquiv.apply_symm_apply _ _
  have hw (m : ℕ) : weightCharacter (m • coordLeftEulerWeight a) g =
      weightCharacter (coordLeftEulerWeight a) g ^ m := by
    induction m with
    | zero => simp [weightCharacter]
    | succ m ih =>
      rw [succ_nsmul, pow_succ, ← ih]
      simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]
  rw [eval_polynomialGaugePullback, ← hx, inverseGaugeCoords_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eulerWeightLeft_eq_coordLeftEulerWeight,
    hw, Units.val_pow_eq_pow_val, weightCharacter_coordLeftEulerWeight]
  let e := (vertexCoords a b ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ τ)
  let f := arrowCoords a b ℂ
  let u : GaugeGroup ℂ Q.Vertex (fun i => Fin (a i) → ℂ) := 1
  let L := LinearMap.toMatrix'
    ((f.toLinearMap.comp (arrowChange u⁻¹ g⁻¹).toLinearMap).comp f.symm.toLinearMap)
  let R := LinearMap.toMatrix'
    ((e.toLinearMap.comp (familyChange u g⁻¹⁻¹).toLinearMap).comp e.symm.toLinearMap)
  let P := fun Z : CoordRep ℂ Q.Vertex b => G.map (eval (arrowCoords b b ℂ Z))
  have hP : P (g⁻¹ • W) = χ_right a g⁻¹ ^ n • (L * P W * R) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    let F := familyChange u g⁻¹⁻¹ (e.symm v)
    have hF : familyChange u g⁻¹ F = e.symm v := by
      funext i
      apply LinearMap.ext
      intro y
      change g⁻¹ i (g⁻¹⁻¹ i (e.symm v i y)) = _
      simp
    have hh := congrArg f (hg W g⁻¹ F)
    dsimp only at hh
    rw [f.apply_symm_apply, show familyChange 1 g⁻¹ F = _ from hF,
      e.apply_symm_apply, map_smul] at hh
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact hh
  let H := (diffMatrix ξ (0 : CoordRep ℂ Q.Vertex b)).submatrix id τ
  have h := square_gauge_coordinates (a := a) τ g⁻¹
  have he (A : CoordRep ℂ Q.Vertex a) :
      (diffMatrix A (g⁻¹ • W)).submatrix id τ = L * (diffMatrix A W).submatrix id τ * R :=
    h.2 A W
  have hH : H = L * H * R := by simpa only [smul_zero] using h.2 ξ 0
  have hE (Z : CoordRep ℂ Q.Vertex b) :
      (sourceExtensionBlock τ ξ).map (eval (arrowCoords b b ℂ Z)) = H := by
    ext i j
    exact eval_C _
  have hA (A : CoordRep ℂ Q.Vertex a) (Z : CoordRep ℂ Q.Vertex b) :
      ((rightSchofieldMatrix τ A).adjugate).map (eval (arrowCoords b b ℂ Z)) =
        ((diffMatrix A Z).submatrix id τ).adjugate := by
    rw [← eval_rightSchofieldMatrix]
    exact RingHom.map_adjugate _ _
  simp only [AddMonoidHom.map_trace, Matrix.map_mul, hA, hE, he]
  dsimp only [P] at hP
  rw [hP, Matrix.mul_smul, Matrix.trace_smul]
  conv_lhs => rw [hH]
  rw [extensionTrace_change, show L.det * R.det = _ from h.1, pow_add, smul_eq_mul, ← mul_assoc]

/-- It suffices to realize polynomial matrix values at a single stable point. -/
theorem spansOppositeBlocks_of_covariantValue (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep ℂ Q.Vertex b) (n : ℕ) (h : ∀ T, CovariantValue a B n T) :
    SpansOppositeBlocks τ (traceWeightSpace τ (n + 2)) := by
  apply spansOppositeBlocks_of_one_target τ _ (arrowCoords b b ℂ B)
  intro i j
  obtain ⟨G, hG, hg⟩ := exists_covariant_oppositeBlock_units τ B n h i j
  exact ⟨G, mem_traceWeightSpace_of_complex τ (n + 2) G (trace_mem_of_covariance τ G n hg), hG⟩

@[expose] def CoverValueStabilization : Prop :=
  ∀ (p : Pair), p.IsStableNegative → Sincere p.source → Sincere p.target →
    PrimitiveDimension p.target → characterGcdOne p.target (eulerWeightLeft p.source) →
    ¬ p.DetIrreducible → ∀ m : ℕ, 0 < m →
    ∀ τ : AIdx (m • p.source) p.target ≃ VIdx (m • p.source) p.target,
      CoversRay τ (eulerWeightLeft p.source) →
      ∃ B : CoordRep ℂ p.quiver.Vertex p.target,
        IsDimensionStable (eulerWeightLeft p.source) B ∧
        ∀ n ≥ circ ℂ (m • p.source) p.target, ∀ T,
          CovariantValue (m • p.source) B (n + 1) T → CovariantValue (m • p.source) B n T

/-- The uniformity in P3 follows from stabilization on the individual
quiver and the Stage I growth estimate for the reciprocal stretch. -/
theorem boundedTraceSpan_of_stabilization (h : CoverValueStabilization) : BoundedTraceSpan := by
  intro k D hk _ d m hm
  obtain ⟨C, hC⟩ := uniform_lrStretch_growth (k := k) (by lia) d
  refine ⟨C * m ^ d + 2, ?_⟩
  intro p M ha hb hp hg hi hpk hpd _ τ hc
  obtain ⟨B, hB, hval⟩ := h p M.stable_negative ha hb hp hg hi m hm τ hc
  let r := circ ℂ (m • p.source) p.target
  obtain ⟨lam, μ, ν, hv, hl, hf⟩ := exists_reciprocal_stretch p M.stable_negative hpk
    (hasLRSubpairRealizations_of_allPositive p M.all_positive_lr) hpd.le
  have hr : r ≤ C * m ^ d := (hf m hm).symm.trans_le (hC lam μ ν hv hl m hm)
  refine ⟨r + 2, by lia, by lia, spansOppositeBlocks_of_covariantValue τ B r ?_⟩
  have hpt := (mem_eulerRay_iff_semistable (positivePairIndexing M.stable_negative.1) B).mpr
    hB.isSemistable
  obtain ⟨A, hA⟩ := (hc _).mp hpt
  have hne : schofieldDet τ A B ≠ 0 := by
    rw [← eval_schofieldPolyRight]
    exact hA
  have hstable : IsDimensionStable (leftEulerWeight (m • p.source)) B := by
    change IsDimensionStable (eulerWeightLeft (m • p.source)) B
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, coordLeftEulerWeight_nsmul]
    exact (isDimensionStable_nsmul_character_iff _ _ hm).mpr hB
  exact covariantValue_of_stabilization τ hstable hne hval

end StretchedLRFiniteness.Skeleton
