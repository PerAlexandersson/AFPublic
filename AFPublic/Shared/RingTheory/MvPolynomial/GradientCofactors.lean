/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Choose

/-! # Cofactors of polynomial gradients -/

public section

namespace MvPolynomial

open scoped Matrix

/-- A gradient relation with a common denominator can be divided by that denominator
when its cofactor numerators are divisible by the Jacobian determinant. -/
theorem exists_gradient_or_jacobian_obstruction {k σ ι : Type} [Field k]
    [Fintype ι] [DecidableEq ι] [Finite σ] (P : ι → MvPolynomial σ k) (e : ι ≃ σ)
    (hJ : polynomialJacobianMinor P e ≠ 0) (f d : MvPolynomial σ k)
    (g : ι → MvPolynomial σ k) (hd : d ≠ 0)
    (hg : ∀ j, d * pderiv j f = ∑ i, g i * pderiv j (P i)) :
    (∃ h : ι → MvPolynomial σ k, (∀ i, d * h i = g i) ∧
      ∀ j, pderiv j f = ∑ i, h i * pderiv j (P i)) ∨
    ∃ (i : ι) (u : MvPolynomial σ k),
      ¬ polynomialJacobianMinor P e ∣ u ∧ d * u = polynomialJacobianMinor P e * g i := by
  let A : Matrix ι ι (MvPolynomial σ k) := Matrix.of fun j i ↦ pderiv (e j) (P i)
  let y : ι → MvPolynomial σ k := fun j ↦ pderiv (e j) f
  let u := A.adjugate *ᵥ y
  have he : A *ᵥ g = d • y := by
    funext j
    simpa only [Matrix.mulVec_apply_eq_sum, A, Matrix.of_apply, y, Pi.smul_apply,
      smul_eq_mul, mul_comm] using (hg (e j)).symm
  have hU : d • u = A.det • g := by
    change d • (A.adjugate *ᵥ y) = A.det • g
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hu (i : ι) : d * u i = polynomialJacobianMinor P e * g i := congrFun hU i
  classical
  by_cases hall : ∀ i, polynomialJacobianMinor P e ∣ u i
  · choose h hmul using hall
    have hh (i : ι) : d * h i = g i := by
      apply mul_left_cancel₀ hJ
      rw [← hu i, hmul i]
      ac_rfl
    refine Or.inl ⟨h, hh, fun j ↦ mul_left_cancel₀ hd ?_⟩
    rw [hg j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, hh]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    exact Or.inr ⟨i, u i, hi, hu i⟩

end MvPolynomial
