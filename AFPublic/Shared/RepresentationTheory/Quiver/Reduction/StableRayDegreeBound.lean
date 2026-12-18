/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayGrowthAlgebra
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Uniform polynomial degree along target character rays -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Fixed-dimensional opposite-quiver spanning bounds every target semi-invariant
by the size of its Schofield matrix. -/
theorem totalDegree_le_of_target_euler_weight
    (hS : SourceDeterminantalSpanningInput k Qᵒᵖ) {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) {p : MvPolynomial (RepVar b) k}
    (hp : p ∈ semiInvariants k b (coordLeftEulerWeight a)) :
    p.totalDegree ≤ ∑ i, a i * b i := by
  classical
  have hq := rename_mem_semiInvariants_opposite hp
  have hw : (fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop) =
      eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) :=
    funext fun i ↦ (eulerWeightRight_op a i.unop).symm
  rw [hw] at hq
  have h := semiInvariants_le_restrictTotalDegree_of_span (oppositeSchofieldIndex tau)
    (hS _ _ (oppositeSchofieldIndex tau)) hq
  have hd := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp h
  have hr := MvPolynomial.totalDegree_renameEquiv (R := k) (oppositeRepVarEquiv b) p
  change (MvPolynomial.rename (oppositeRepVarEquiv b) p).totalDegree = p.totalDegree at hr
  rw [hr] at hd
  have hc : Fintype.card (VIdx (fun i : Qᵒᵖ ↦ b i.unop)
      (fun i : Qᵒᵖ ↦ a i.unop)) = ∑ i, a i * b i := by
    simp only [VIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact (Equiv.sum_comp (Opposite.equivToOpposite (α := Q)) _).symm
  rwa [hc] at hd

/-- Orthogonality produces the square Schofield index sets at every multiple. -/
theorem exists_schofieldIndex_nsmul {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0) (m : ℕ) :
    Nonempty (AIdx (m • a) b ≃ VIdx (m • a) b) := by
  classical
  have hm : eulerForm Q (fun i ↦ ((m • a) i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [eulerForm_mul_left, he, mul_zero]
  have hc := card_VIdx_sub_card_AIdx (m • a) b
  rw [hm] at hc
  exact ⟨Fintype.equivOfCardEq (by lia)⟩

/-- Every section of the `m`th target character space has total degree at most
`m * ∑ aᵢbᵢ`; the estimate follows from DW and acyclic stabilization alone. -/
theorem totalDegree_le_target_ray [IsAlgClosed k] [CharZero k]
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning k a) {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (m : ℕ) {p : MvPolynomial (RepVar b) k}
    (hp : p ∈ semiInvariants k b (m • leftEulerWeight a)) :
    p.totalDegree ≤ m * ∑ i, a i * b i := by
  obtain ⟨tau⟩ := exists_schofieldIndex_nsmul he m
  rw [← coordLeftEulerWeight_nsmul] at hp
  have h := totalDegree_le_of_target_euler_weight
    (sourceDeterminantalSpanningInput_of_acyclic (isAcyclicBy_opposite hQ) hDop) tau hp
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using h

end Quiver.RepSpace.Reduction

namespace MvPolynomial

variable {k σ ι : Type*} [Field k] [Finite σ]

/-- Affine polynomial substitution does not increase total degree. -/
theorem totalDegree_aeval_le_of_degree_one (f : σ → MvPolynomial ι k)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ k) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine (totalDegree_mul _ _).trans ?_
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  calc
    (∏ i, f i ^ d i).totalDegree ≤ ∑ i, (f i ^ d i).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ ↦
      (totalDegree_pow _ _).trans (by have := hf i; nlinarith)
    _ ≤ p.totalDegree := by
      simpa only [Finsupp.sum_fintype d (fun (_ : σ) (e : ℕ) ↦ e) (fun _ ↦ rfl)] using
        le_totalDegree hd

end MvPolynomial

namespace Quiver.RepSpace.Reduction

open Module Filter LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- An injective affine restriction with `r` coordinates yields the upper growth
exponent `r`, using the fixed-dimensional DW degree bound. -/
theorem target_rayGrowthUpperBound_of_injective_affineRestriction
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a) {a b : Q → ℕ}
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (r : ℕ) (f : RepVar b → MvPolynomial (Fin r) ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1)
    (hF : ∀ m : ℕ, Function.Injective
      ((MvPolynomial.aeval f).toLinearMap.comp
        (semiInvariants ℂ b (m • leftEulerWeight a)).subtype)) :
    RayGrowthUpperBound (fun m ↦ finrank ℂ (semiInvariants ℂ b (m • leftEulerWeight a)))
      r := by
  let D := ∑ i, a i * b i
  refine ⟨(D + 1) ^ r, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := MvPolynomial.finrank_le_box_of_injective_totalDegree
    ((MvPolynomial.aeval f).toLinearMap.comp
      (semiInvariants ℂ b (m • leftEulerWeight a)).subtype) (hF m) (m * D)
    (fun p ↦ (MvPolynomial.totalDegree_aeval_le_of_degree_one f hf p.val).trans
      (totalDegree_le_target_ray hQ hDop he m p.property))
  simp only [Fintype.card_fin] at h
  refine h.trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- The upper stable-ray degree comparison follows from an injective affine
restriction to the expected number of coordinates. -/
theorem lrDim_le_stable_ext_of_injective_affineRestriction
    (hR : CircleReciprocityInput ℂ Q) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a) {a b : Q → ℕ}
    {B : CoordRep ℂ Q b} (hB : IsDimensionStable (leftEulerWeight a) B)
    {lam mu nu : YoungDiagram} (hreal : ReciprocalLRRealization a b lam mu nu)
    (f : RepVar b → MvPolynomial (Fin (finrank ℂ (extSpace B B))) ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1)
    (hF : ∀ m : ℕ, Function.Injective
      ((MvPolynomial.aeval f).toLinearMap.comp
        (semiInvariants ℂ b (m • leftEulerWeight a)).subtype)) :
    lrDim lam.transpose mu.transpose nu.transpose ≤ finrank ℂ (extSpace B B) := by
  obtain ⟨he, _⟩ := euler_hom_eq_zero_of_stable B hB
  have hpos : 0 < lrStretch lam.transpose mu.transpose nu.transpose 1 := by
    rw [hreal 1 le_rfl]
    simpa using circ_pos_of_stable (hD a) B hB
  apply lrDim_le_of_rayGrowthUpperBound hpos
  obtain ⟨C, hC⟩ := target_rayGrowthUpperBound_of_injective_affineRestriction
    hQ hDop he _ f hf hF
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  rwa [hreal n h1, ← finrank_target_ray_eq_circ hR]

end Quiver.RepSpace.Reduction
