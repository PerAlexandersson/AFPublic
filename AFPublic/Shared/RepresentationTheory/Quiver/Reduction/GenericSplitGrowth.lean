/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySliceRestriction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplit
import AFPublic.Shared.RingTheory.MvPolynomial.BigradedSubalgebra
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayGrowthAlgebra
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Growth bounds for the generic-split construction -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open Module Filter

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

private theorem eulerForm_nsmul_right_zero {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0) (n : ℕ) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ ((n • b) i : ℤ)) = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, eulerForm_mul_right, he, mul_zero]

/-- The slice argument applies directly on the source representation space. -/
theorem source_rayGrowthUpperBound_of_spanning
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a) {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (A : CoordRep ℂ Q a) :
    RayGrowthUpperBound (fun n ↦ circ ℂ a (n • b)) (finrank ℂ (extSpace A A)) := by
  classical
  let r := finrank ℂ (extSpace A A)
  obtain ⟨L, hL⟩ := exists_transverse_linearSlice A
  let f := MvPolynomial.affineCoordinates (arrowCoords a a ℂ A) L
  let D := ∑ i, a i * b i
  have hS := sourceDeterminantalSpanningInput_of_acyclic hQ hD
  refine ⟨(D + 1) ^ r, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let τ := schofieldIndexOfEulerZero a (n • b) (eulerForm_nsmul_right_zero he n)
  have hdeg (p : semiInvariants ℂ a (eulerWeightRight (n • b))) :
      (MvPolynomial.aeval f p.val).totalDegree ≤ n * D := by
    have hp := semiInvariants_le_restrictTotalDegree_of_span τ (hS _ _ τ) p.property
    have hd := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
    have hc : Fintype.card (VIdx a (n • b)) = n * D := by
      simp only [VIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Pi.smul_apply, smul_eq_mul]
      dsimp [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hc] at hd
    exact (MvPolynomial.totalDegree_aeval_le_of_degree_one f
      (MvPolynomial.totalDegree_affineCoordinates_le _ L) p.val).trans hd
  have h := MvPolynomial.finrank_le_box_of_injective_totalDegree
    ((MvPolynomial.aeval f).toLinearMap.comp
      (semiInvariants ℂ a (eulerWeightRight (n • b))).subtype)
    (affineSliceRestriction_injective A r L hL _) (n * D) hdeg
  simp only [Fintype.card_fin] at h
  apply h.trans
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith

/-- Only positive degrees are needed. The zero-character invariant space need not
be identified to run this induction. -/
theorem semiInvariants_nsmul_eq_pow_of_genericExt_self_zero
    (hS : SourceDeterminantalSpanningInput ℂ Q) {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hExt : genericExt b b ℂ = 0) {n : ℕ} (hn : 1 ≤ n) :
    semiInvariants ℂ a (eulerWeightRight (n • b)) =
      semiInvariants ℂ a (eulerWeightRight b) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hExtn : genericExt (n • b) b ℂ = 0 := by
      simpa only [one_smul] using genericExt_nsmul_eq_zero hExt n 1
    rw [show (n + 1) • b = n • b + b by simp [add_smul],
      semiInvariants_add_eq_mul_of_genericExt_zero hS (eulerForm_nsmul_right_zero he n) he hExtn,
      ih, pow_succ]

/-- The elementary monomial count gives exponent `k-1` for the powers of a
`k`-dimensional complete unit space. -/
theorem rayGrowthUpperBound_of_genericExt_self_zero
    {a b : Q → ℕ}
    (hD : DeterminantalSpanning ℂ a) (hS : SourceDeterminantalSpanningInput ℂ Q)
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hExt : genericExt b b ℂ = 0) (hpos : 0 < circ ℂ a b) :
    RayGrowthUpperBound (fun n ↦ circ ℂ a (n • b)) (circ ℂ a b - 1) := by
  let U := semiInvariants ℂ a (eulerWeightRight b)
  let j := circ ℂ a b
  have := hD.finiteDimensional (eulerWeightRight b)
  have : Module.Finite ℂ (1 : Submodule ℂ (MvPolynomial (RepVar a) ℂ)) := by
    rw [Submodule.one_eq_span]
    exact Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
  refine ⟨j ^ (j - 1), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcount := Submodule.finrank_pow_mul_le U (1 : Submodule ℂ
    (MvPolynomial (RepVar a) ℂ)) n
  rw [mul_one] at hcount
  have hdim1 : finrank ℂ (1 : Submodule ℂ (MvPolynomial (RepVar a) ℂ)) = 1 := by
    rw [Submodule.one_eq_span]
    exact finrank_span_singleton one_ne_zero
  rw [hdim1, one_mul] at hcount
  change finrank ℂ ↥(U ^ n) ≤ (n + j - 1).choose (j - 1) at hcount
  have hbound : n + j - 1 ≤ j * n := by
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  calc
    circ ℂ a (n • b) = finrank ℂ ↥(U ^ n) := by
      unfold circ
      rw [semiInvariants_nsmul_eq_pow_of_genericExt_self_zero hS he hExt hn]
    _ ≤ (n + j - 1).choose (j - 1) := hcount
    _ ≤ (n + j - 1) ^ (j - 1) := Nat.choose_le_pow _ _
    _ ≤ (j * n) ^ (j - 1) := Nat.pow_le_pow_left hbound _
    _ = j ^ (j - 1) * n ^ (j - 1) := mul_pow _ _ _

/-- Two independent sections separate two stable orbits: one linear combination
vanishes at the first point and does not vanish at a second stable point.
Consequently a stable nonnegative-Euler dimension has generic self-Ext zero. -/
theorem genericExt_self_zero_of_stable_nonnegative {b : Q → ℕ} {θ : Q → ℤ}
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable θ B)
    [Module.Finite ℂ (semiInvariants ℂ b θ)]
    (hsections : 2 ≤ finrank ℂ (semiInvariants ℂ b θ))
    (he : 0 ≤ eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ))) :
    genericExt b b ℂ = 0 := by
  classical
  let V := semiInvariants ℂ b θ
  let bas := Module.finBasis ℂ V
  let i : Fin (finrank ℂ V) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hsections⟩
  let j : Fin (finrank ℂ V) := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hsections⟩
  let p := (bas i).val
  let q := (bas j).val
  have hq : q ≠ 0 := fun hz ↦ bas.ne_zero j (Subtype.ext hz)
  have hgen := generically_isDimensionStable_of_exists b θ hstable
  have hqgen : MvPolynomial.Generically ℂ fun x : RepVar b → ℂ ↦
      MvPolynomial.eval x q ≠ 0 := ⟨q, hq, fun _ hx ↦ hx⟩
  obtain ⟨x, hxstable, hxq⟩ := (hgen.and hqgen).exists_point
  let B : CoordRep ℂ Q b := (arrowCoords b b ℂ).symm x
  let c := MvPolynomial.eval x p / MvPolynomial.eval x q
  let r := p - c • q
  have hr : r ≠ 0 := by
    intro hz
    have heq : bas i = c • bas j := Subtype.ext (sub_eq_zero.mp hz)
    have h := congrArg (fun z : V ↦ bas.repr z i) heq
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; change 0 = 1 at this; lia
    simp [hij] at h
  have hrmem : r ∈ semiInvariants ℂ b θ :=
    V.sub_mem (bas i).property (V.smul_mem c (bas j).property)
  have hrx : MvPolynomial.eval x r = 0 := by
    simp only [r, map_sub, MvPolynomial.smul_eval, c]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hxq).symm
  have hrgen : MvPolynomial.Generically ℂ fun y : RepVar b → ℂ ↦
      MvPolynomial.eval y r ≠ 0 := ⟨r, hr, fun _ hy ↦ hy⟩
  obtain ⟨y, hystable, hyr⟩ := (hgen.and hrgen).exists_point
  let C : CoordRep ℂ Q b := (arrowCoords b b ℂ).symm y
  have hnoniso : ¬ ∃ e : ∀ v, (Fin (b v) → ℂ) ≃ₗ[ℂ] (Fin (b v) → ℂ),
      ∀ v w (f : v ⟶ w), (C v w f).comp (e v).toLinearMap =
        (e w).toLinearMap.comp (B v w f) := by
    rintro ⟨e, heq⟩
    let g : GaugeGroup ℂ Q (fun v ↦ Fin (b v) → ℂ) := e
    have hCB : C = g • B := by
      refine Quiver.RepSpace.ext fun v w f ↦ LinearMap.ext fun z ↦ ?_
      have h := LinearMap.congr_fun (heq v w f) ((e v).symm z)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, gaugeSmul_apply, g] using h
    have h := congrArg (MvPolynomial.eval (arrowCoords b b ℂ (g • B))) (hrmem g)
    rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, inv_smul_smul,
      ← hCB] at h
    have hB : arrowCoords b b ℂ B = x := LinearEquiv.apply_symm_apply _ _
    have hC : arrowCoords b b ℂ C = y := LinearEquiv.apply_symm_apply _ _
    rw [hB, hrx, MvPolynomial.smul_eval, hC] at h
    exact hyr ((mul_eq_zero.mp h.symm).resolve_left (Units.ne_zero _))
  have hHom : finrank ℂ (homSpace B C) = 0 := by
    apply Submodule.finrank_eq_zero.mpr
    refine eq_bot_iff.mpr fun f hf ↦ ?_
    change f = 0
    by_contra hn
    exact hnoniso (exists_equiv_of_ne_zero_of_isDimensionStable hxstable hystable
      ⟨f, hf⟩ (fun hz ↦ hn (congrArg Subtype.val hz)))
  have hExt := finrank_homSpace_sub_finrank_extSpace B C
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hHom,
    Nat.cast_zero, zero_sub] at hExt
  have hzero : finrank ℂ (extSpace B C) = 0 := by lia
  exact Nat.eq_zero_of_le_zero ((genericExt_le B C).trans_eq hzero)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Opposite duality reverses an Ext-zero cut. -/
theorem genericExt_opposite_eq_zero [∀ i j : Q, Finite (i ⟶ j)]
    {a c : Q → ℕ} (h : genericExt a c ℂ = 0) :
    genericExt (fun i : Qᵒᵖ ↦ c i.unop) (fun i : Qᵒᵖ ↦ a i.unop) ℂ = 0 := by
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  obtain ⟨A, C, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq a c ℂ
  have hle := genericExt_le (opCoordRep C) (opCoordRep A)
  rw [finrank_extSpace_opCoordRep, hE, h] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Source splitting has the same two coefficient inequalities. Duality reverses
its factor order, which has no effect on the numerical bounds. -/
theorem circ_source_add_split_bounds
    (hR : CircleReciprocityInput ℂ Q)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a)
    (hSop : SourceDeterminantalSpanningInput ℂ Qᵒᵖ) {a c b : Q → ℕ}
    (ha : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hc : eulerForm Q (fun v ↦ (c v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hExt : genericExt a c ℂ = 0) (hpos : 0 < circ ℂ (a + c) b) :
    0 < circ ℂ a b ∧ 0 < circ ℂ c b ∧
      circ ℂ a b + circ ℂ c b ≤ circ ℂ (a + c) b + 1 ∧
      circ ℂ (a + c) b ≤ circ ℂ a b * circ ℂ c b := by
  have haop := (eulerForm_opposite_nat a b).trans ha
  have hcop := (eulerForm_opposite_nat c b).trans hc
  rw [circ_eq_circ_opposite hR] at hpos
  have h := circ_add_split_bounds (hDop _) hSop hcop haop
    (genericExt_opposite_eq_zero hExt) (by simpa only [Pi.add_def, add_comm] using hpos)
  rw [← circ_eq_circ_opposite hR c b, ← circ_eq_circ_opposite hR a b] at h
  have hsum : circ ℂ (fun i : Qᵒᵖ ↦ b i.unop)
      ((fun i : Qᵒᵖ ↦ c i.unop) + fun i : Qᵒᵖ ↦ a i.unop) =
        circ ℂ (a + c) b := by
    rw [circ_eq_circ_opposite hR]
    congr 1
    funext i
    exact Nat.add_comm _ _
  rw [hsum] at h
  exact ⟨h.2.1, h.1, by simpa only [add_comm] using h.2.2.1,
    by simpa only [mul_comm] using h.2.2.2⟩

/-- Source splitting gives a product upper bound on every horizontal stretch. -/
theorem circ_source_add_ray_le_mul
    (hR : CircleReciprocityInput ℂ Q)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a)
    (hSop : SourceDeterminantalSpanningInput ℂ Qᵒᵖ) {a c b : Q → ℕ}
    (ha : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hc : eulerForm Q (fun v ↦ (c v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hExt : genericExt a c ℂ = 0) (n : ℕ) :
    circ ℂ (a + c) (n • b) ≤ circ ℂ a (n • b) * circ ℂ c (n • b) := by
  rw [circ_eq_circ_opposite hR (a + c), circ_eq_circ_opposite hR a,
    circ_eq_circ_opposite hR c]
  have h := circ_add_le_mul_of_genericExt_zero (hDop _) hSop
    ((eulerForm_opposite_nat c (n • b)).trans (eulerForm_nsmul_right_zero hc n))
    ((eulerForm_opposite_nat a (n • b)).trans (eulerForm_nsmul_right_zero ha n))
    (genericExt_opposite_eq_zero hExt)
  simpa only [Pi.add_def, add_comm, mul_comm] using h

end Quiver.RepSpace.Reduction
