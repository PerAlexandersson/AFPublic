/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import AFPublic.Shared.RingTheory.MvPolynomial.FirstVariation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional

/-! # The mixed second coefficient of a polynomial on a line -/

public section

namespace MvPolynomial

variable {σ k : Type} [Field k]

private theorem coeff_lineAt_mul_X (x v : σ → k) (p : MvPolynomial σ k) (j : σ) (n : ℕ) :
    (lineAt x v (p * X j)).coeff (n + 1) =
      (lineAt x v p).coeff (n + 1) * x j + (lineAt x v p).coeff n * v j := by
  have hX : lineAt x v (X j) = Polynomial.C (x j) + Polynomial.X * Polynomial.C (v j) :=
    aeval_X _ j
  rw [map_mul, hX, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]

private theorem coeff_one_lineAt_eq_gradient_sum [Fintype σ] (x v : σ → k)
    (p : MvPolynomial σ k) :
    (lineAt x v p).coeff 1 = ∑ i, v i * eval x (pderiv i p) := by
  let P : Unit → MvPolynomial σ k := fun _ ↦ p
  have he : ((TauCeti.jacobiMatrixAt P x).mulVec v) () = (lineAt x v p).coeff 1 :=
    TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one P x v ()
  simpa only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, P, mul_comm] using he.symm

/-- Polarizing the second coefficient gives the directional derivative of
the gradient, paired with the other direction. -/
theorem mixed_line_eq_sum [Fintype σ] (x y z : σ → k) (p : MvPolynomial σ k) :
    (lineAt x (y + z) p).coeff 2 - (lineAt x y p).coeff 2 - (lineAt x z p).coeff 2 =
      ∑ i, y i * (lineAt x z (pderiv i p)).coeff 1 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [lineAt, aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C_succ, pderiv_C,
      map_zero, Polynomial.coeff_zero, mul_zero, sub_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
    linear_combination hp + hq
  | mul_X p j hp =>
    have h₂ (v : σ → k) : (lineAt x v (p * X j)).coeff 2 =
        (lineAt x v p).coeff 2 * x j + (lineAt x v p).coeff 1 * v j :=
      coeff_lineAt_mul_X x v p j 1
    have h₁ (i : σ) : (lineAt x z (pderiv i p * X j)).coeff 1 =
        (lineAt x z (pderiv i p)).coeff 1 * x j + eval x (pderiv i p) * z j := by
      rw [show (lineAt x z (pderiv i p * X j)).coeff 1 = _ from
        coeff_lineAt_mul_X x z (pderiv i p) j 0, coeff_zero_lineAt]
    have hd (i : σ) :
        (lineAt x z (pderiv i (p * X j))).coeff 1 =
          (lineAt x z (pderiv i p)).coeff 1 * x j + eval x (pderiv i p) * z j +
            (if i = j then (lineAt x z p).coeff 1 else 0) := by
      rw [pderiv_mul, map_add, Polynomial.coeff_add, h₁]
      by_cases hi : i = j
      · subst i
        rw [pderiv_X_self, mul_one, ite_eq_left rfl]
      · rw [pderiv_X_of_ne (Ne.symm hi), mul_zero, map_zero, Polynomial.coeff_zero, ite_eq_right hi]
    have hs :
        (∑ i, y i * (lineAt x z (pderiv i (p * X j))).coeff 1) =
          (∑ i, y i * (lineAt x z (pderiv i p)).coeff 1) * x j +
            (lineAt x y p).coeff 1 * z j + y j * (lineAt x z p).coeff 1 := by
      simp only [hd, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, mul_ite,
        mul_zero, Fintype.sum_ite_eq', ← coeff_one_lineAt_eq_gradient_sum]
    rw [h₂ (y + z), h₂ y, h₂ z, hs, ← hp, coeff_one_lineAt_add, Pi.add_apply]
    ring

end MvPolynomial
