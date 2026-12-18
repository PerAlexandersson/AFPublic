/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! # Divisibility of pulled-back gradients and Jacobian minors -/

public section

namespace MvPolynomial

open scoped Matrix

/-- A common divisor of the derivatives of a pullback divides each pulled-back
derivative multiplied by the selected Jacobian determinant. -/
theorem dvd_polynomialJacobianMinor_of_dvd_pderiv {k σ ι : Type} [CommRing k]
    [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomial σ k) (e : ι ≃ σ)
    (p : MvPolynomial ι k) (d : MvPolynomial σ k)
    (h : ∀ i, d ∣ pderiv i (aeval f p)) (j : ι) :
    d ∣ polynomialJacobianMinor f e * aeval f (pderiv j p) := by
  let J : Matrix ι ι (MvPolynomial σ k) := Matrix.of fun i j ↦ pderiv (e i) (f j)
  let x : ι → MvPolynomial σ k := fun i ↦ aeval f (pderiv i p)
  let y : ι → MvPolynomial σ k := fun i ↦ pderiv (e i) (aeval f p)
  have hJ : J *ᵥ x = y := by
    funext i
    simpa only [J, x, y, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using
      (pderiv_aeval f (e i) p).symm
  have hJy : J.adjugate *ᵥ y = J.det • x := by
    rw [← hJ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  change d ∣ J.det * x j
  rw [show J.det * x j = (J.adjugate *ᵥ y) j from (congrFun hJy j).symm,
    Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (h (e i)) _

end MvPolynomial
