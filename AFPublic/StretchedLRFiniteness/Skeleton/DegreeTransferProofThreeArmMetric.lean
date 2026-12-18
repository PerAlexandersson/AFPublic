/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DegreeTransferProofLorentz
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# The positive hyperplane of the actual three-arm Euler lattice

## Main declarations

* `threeArmMetric_positive`: the central-coordinate-zero hyperplane is positive.
* `HasPositiveHyperplane.restrict`: an injective Euler-lattice embedding inherits this property.

Source: companion `moduli-theorem-4`, the lattice-embedding step of the final-model argument.
Deleting the center leaves three type-A chains. Positivity of their Cartan matrices is
proved in Tau Ceti at d91980bd. This is an algebraic statement about the original quiver;
existence of the required final-model embedding is a separate reduction problem.
-/

@[expose] public section

noncomputable section

open Matrix

namespace StretchedLRFiniteness.Skeleton

/-- The actual Euler matrix, counting the arrows of the three-arm quiver. -/
def threeArmEulerMatrix (W : ℕ) : Matrix (ThreeArm W) (ThreeArm W) ℝ :=
  fun i j ↦ (if i = j then 1 else 0) - Fintype.card (i ⟶ j)

/-- The symmetric part of the actual three-arm Euler matrix. -/
def threeArmMetric (W : ℕ) : Matrix (ThreeArm W) (ThreeArm W) ℝ :=
  fun i j ↦ (threeArmEulerMatrix W i j + threeArmEulerMatrix W j i) / 2

/-- Restricting to the arms gives one half of three disjoint Cartan matrices. -/
theorem threeArmMetric_arm (W : ℕ) (a b : Fin 3) (i j : Fin W) :
    threeArmMetric W (.inl (a, i)) (.inl (b, j)) =
      if a = b then ((CartanMatrix.A W i j : ℤ) : ℝ) / 2 else 0 := by
  classical
  have hcard (u v : ThreeArm W) :
      Fintype.card (u ⟶ v) = if threeArmRel u v then 1 else 0 := by
    change Fintype.card (PLift (threeArmRel u v)) = _
    by_cases h : threeArmRel u v <;> simp [h]
  by_cases hab : a = b
  · subst b
    by_cases hij : i = j
    · subst j
      simp [threeArmMetric, threeArmEulerMatrix, hcard, threeArmRel, CartanMatrix.A]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hn : i.val + 1 = j.val
      · have hp : ¬ j.val + 1 = i.val := by lia
        norm_num [threeArmMetric, threeArmEulerMatrix, hcard, threeArmRel, CartanMatrix.A,
          hij, hji, hn, hp]
      · by_cases hp : j.val + 1 = i.val <;>
          norm_num [threeArmMetric, threeArmEulerMatrix, hcard, threeArmRel, CartanMatrix.A,
            hij, hji, hn, hp]
  · have hba : b ≠ a := Ne.symm hab
    simp [threeArmMetric, threeArmEulerMatrix, hcard, threeArmRel, hab, hba]

/-- On the central-coordinate-zero hyperplane the quadratic form splits into its arms. -/
theorem threeArmMetric_quadratic (W : ℕ) (x : ThreeArm W → ℝ)
    (hc : x (.inr ()) = 0) :
    x ⬝ᵥ threeArmMetric W *ᵥ x =
      ∑ a : Fin 3, (1 / 2 : ℝ) * ((fun i ↦ x (.inl (a, i))) ⬝ᵥ
        (CartanMatrix.A W).map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ x (.inl (a, i)))) := by
  classical
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, hc,
    mul_zero, zero_mul, add_zero, threeArmMetric_arm, Fintype.sum_prod_type,
    map_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

/-- The central coordinate is an explicit positive hyperplane of the original quiver.
No signature or positivity premise is used. -/
theorem threeArmMetric_positive (W : ℕ) :
    DegreeTransferLorentz.HasPositiveHyperplane (threeArmMetric W) := by
  classical
  refine ⟨LinearMap.proj (.inr ()), fun x hx hc ↦ ?_⟩
  change x (.inr ()) = 0 at hc
  rw [threeArmMetric_quadratic W x hc]
  have hA : ((CartanMatrix.A W).map (Int.cast : ℤ → ℝ)).PosDef := by
    have hR := (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)).mpr
      (TauCeti.posDef_map_intCast_cartanMatrix_A W)
    simpa only [Matrix.map_map, Function.comp_def, Rat.cast_intCast] using hR
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  cases v with
  | inr v => cases v; exact (hv hc).elim
  | inl v =>
    obtain ⟨a, i⟩ := v
    apply Finset.sum_pos'
    · intro b _
      exact mul_nonneg (by norm_num) (by
        simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (.inl (b, i))))
    · have hne : (fun j ↦ x (.inl (a, j))) ≠ 0 := fun hz ↦ hv (congrFun hz i)
      exact ⟨a, Finset.mem_univ a, mul_pos (by norm_num)
        (by simpa using hA.dotProduct_mulVec_pos hne)⟩

end StretchedLRFiniteness.Skeleton

namespace DegreeTransferLorentz

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A positive hyperplane restricts along any injective lattice embedding preserving
quadratic forms. This includes a final quiver embedded in the original three-arm lattice. -/
theorem HasPositiveHyperplane.restrict {g : Matrix n n ℝ} {h : Matrix m m ℝ}
    (hg : HasPositiveHyperplane g) (e : (m → ℝ) →ₗ[ℝ] (n → ℝ))
    (he : Function.Injective e)
    (hform : ∀ x, e x ⬝ᵥ g *ᵥ e x = x ⬝ᵥ h *ᵥ x) : HasPositiveHyperplane h := by
  obtain ⟨l, hl⟩ := hg
  refine ⟨l.comp e, fun x hx hzero ↦ ?_⟩
  rw [← hform]
  exact hl (e x) (fun hz ↦ hx (he (hz.trans (map_zero e).symm))) hzero

end DegreeTransferLorentz
