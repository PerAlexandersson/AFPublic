/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PointSubrepresentation
import AFPublic.StretchedLRFiniteness.Skeleton.DegreeTransferProofEulerLattice
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import Mathlib.Algebra.Order.Star.Real

/-! # The monotone dimensions needed by the reciprocal three-arm consumers -/

public section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Matrix

/-- The noncentral arm ranks are monotone and bounded by the common central rank. -/
@[expose]
def ThreeArmArmMonotone {W : ℕ} (a : ThreeArm W → ℕ) : Prop :=
  ∀ h : Fin 3, Monotone (fun j : Fin W ↦ a (.inl (h, j))) ∧
    ∀ j, a (.inl (h, j)) ≤ a (.inr ())

/-- Negative self-Euler cannot occur on the three disjoint chains obtained by deleting
or zeroing the centre, including the width-zero case. -/
theorem threeArm_center_pos_of_selfEuler_neg {W : ℕ} (a : ThreeArm W → ℕ)
    (ha : eulerForm (ThreeArm W) (fun v ↦ (a v : ℤ)) (fun v ↦ (a v : ℤ)) < 0) :
    0 < a (.inr ()) := by
  classical
  by_contra hn
  have hc : a (.inr ()) = 0 := by lia
  let x : ThreeArm W → ℝ := fun v ↦ a v
  have hx : x (.inr ()) = 0 := by simp only [x, hc, Nat.cast_zero]
  have hA : ((CartanMatrix.A W).map (Int.cast : ℤ → ℝ)).PosDef := by
    have hR := (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)).mpr
      (TauCeti.posDef_map_intCast_cartanMatrix_A W)
    simpa only [Matrix.map_map, Function.comp_def, Rat.cast_intCast] using hR
  have hnonneg : 0 ≤ x ⬝ᵥ threeArmMetric W *ᵥ x := by
    rw [threeArmMetric_quadratic W x hx]
    exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (by norm_num)
      (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x (.inl (h, j))))
  have hm : threeArmMetric W = (1 / 2 : ℝ) •
      (DegreeTransferEulerLattice.eulerMatrix ℝ (ThreeArm W) +
        (DegreeTransferEulerLattice.eulerMatrix ℝ (ThreeArm W))ᵀ) := by
    ext i j
    simp only [threeArmMetric, threeArmEulerMatrix, DegreeTransferEulerLattice.eulerMatrix,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hm, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec] at hnonneg
  have he := DegreeTransferEulerLattice.eulerMatrix_pairing_int
    (Q := ThreeArm W) (fun v ↦ (a v : ℤ)) (fun v ↦ (a v : ℤ))
  have ha' : (eulerForm (ThreeArm W) (fun v ↦ (a v : ℤ))
      (fun v ↦ (a v : ℤ)) : ℝ) < 0 := by exact_mod_cast ha
  simp only [Int.cast_natCast] at he
  change _ = x ⬝ᵥ DegreeTransferEulerLattice.eulerMatrix ℝ (ThreeArm W) *ᵥ x at he
  simp only [smul_eq_mul] at hnonneg
  linarith

/-- There is an actual arrow from each arm vertex to its unique successor. -/
@[expose]
def threeArmArrow {W : ℕ} (h : Fin 3) (j : Fin W) :
    Sum.inl (h, j) ⟶ threeArmSuccessor h j := by
  apply PLift.up
  simp only [threeArmSuccessor]
  split_ifs with hj
  · simp only [threeArmRel, and_self]
  · change j.val + 1 = W
    have := j.isLt
    lia

/-- Any arrow out of an arm vertex has the prescribed successor as its target. -/
theorem threeArm_arrow_target {W : ℕ} (h : Fin 3) (j : Fin W) (v : ThreeArm W)
    (e : Sum.inl (h, j) ⟶ v) : v = threeArmSuccessor h j := by
  have he : threeArmRel (.inl (h, j)) v := e.down
  cases v with
  | inl v =>
    rcases v with ⟨h', j'⟩
    obtain ⟨hh, hj⟩ := he
    have hs : j.val + 1 < W := by rw [hj]; exact j'.isLt
    simp only [threeArmSuccessor, dite_eq_left hs, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨hh.symm, Fin.ext hj.symm⟩
  | inr v =>
    cases v
    have hs : ¬j.val + 1 < W := by change j.val + 1 = W at he; lia
    simp only [threeArmSuccessor, dite_eq_right hs]

/-- A rank decrease creates a point-supported kernel, so stability makes the weight
at that vertex strictly negative. The nonzero centre makes the kernel proper. -/
theorem threeArm_weight_neg_of_dimension_drop {W : ℕ} {a : ThreeArm W → ℕ}
    {theta : ThreeArm W → ℤ} (A : CoordRep ℂ (ThreeArm W) a) (hA : IsStable theta A)
    (hc : 0 < a (.inr ())) (h : Fin 3) (j : Fin W)
    (hd : a (threeArmSuccessor h j) < a (.inl (h, j))) : theta (.inl (h, j)) < 0 := by
  classical
  let F := A (.inl (h, j)) (threeArmSuccessor h j) (threeArmArrow h j)
  let S := LinearMap.ker F
  have hS : ∀ v (e : Sum.inl (h, j) ⟶ v), S ≤ LinearMap.ker (A _ v e) := by
    intro v e
    have hv := threeArm_arrow_target h j v e
    subst v
    have he : e = threeArmArrow h j := by
      change @Eq (PLift (threeArmRel (.inl (h, j)) (threeArmSuccessor h j))) _ _
      exact Subsingleton.elim _ _
    subst e
    exact le_rfl
  let K := Quiver.RepSpace.Reduction.pointSubrep A (.inl (h, j)) S hS
  have hSne : S ≠ ⊥ := by
    intro hz
    have hi : Function.Injective F := LinearMap.ker_eq_bot.mp hz
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_fin] at hh
    lia
  have hzero : (⊥ : Submodule ℂ (Fin (a (.inr ())) → ℂ)) ≠ ⊤ := by
    intro hz
    have hh := congrArg (fun U : Submodule ℂ (Fin (a (.inr ())) → ℂ) ↦ Module.finrank ℂ U) hz
    simp only [finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at hh
    lia
  have hw := hA.2 K ⟨.inl (h, j), by
    simpa only [K, Quiver.RepSpace.Reduction.pointSubrep_carrier_self] using hSne⟩
    ⟨.inr (), by
      simpa only [K, Quiver.RepSpace.Reduction.pointSubrep_carrier_ne A _ S hS
        (Sum.inl_ne_inr)] using hzero⟩
  rw [Quiver.RepSpace.Reduction.weight_pointSubrep] at hw
  by_contra hn
  have hh := mul_nonneg (le_of_not_gt hn) (Int.natCast_nonneg (Module.finrank ℂ S))
  lia

/-- The actual outgoing arrow count gives the successor difference character. -/
theorem threeArm_eulerWeightRight_arm {W : ℕ} (b : ThreeArm W → ℕ) (h : Fin 3) (j : Fin W) :
    eulerWeightRight b (.inl (h, j)) =
      (b (threeArmSuccessor h j) : ℤ) - b (.inl (h, j)) := by
  classical
  have hcard (v : ThreeArm W) :
      Fintype.card (Sum.inl (h, j) ⟶ v) = if v = threeArmSuccessor h j then 1 else 0 := by
    have hr : threeArmRel (.inl (h, j)) v ↔ v = threeArmSuccessor h j :=
      ⟨fun e ↦ threeArm_arrow_target h j v (PLift.up e), fun hv ↦ by
        subst v
        exact (threeArmArrow h j).down⟩
    change Fintype.card (PLift (threeArmRel (.inl (h, j)) v)) = _
    by_cases hv : v = threeArmSuccessor h j <;> simp only [← hr] at hv ⊢ <;> simp [hv]
  rw [eulerWeightRight_apply]
  simp only [hcard, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end StretchedLRFiniteness.Skeleton
