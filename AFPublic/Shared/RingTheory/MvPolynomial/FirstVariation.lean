/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional

/-!
# First variation along a line

Substituting an affine line into a multivariate polynomial gives a univariate
polynomial whose first coefficient depends linearly on the direction.
-/

public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type} [Field k]

open scoped Polynomial

/-- Substitute the affine line with base point `x` and direction `v`. -/
@[expose] def lineAt (x v : σ → k) : MvPolynomial σ k →ₐ[k] k[X] :=
  aeval (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))

/-- The constant coefficient of a line restriction is evaluation at its base point. -/
theorem coeff_zero_lineAt (x v : σ → k) (p : MvPolynomial σ k) :
    (lineAt x v p).coeff 0 = eval x p := by
  have he : (Polynomial.evalRingHom (0 : k)).comp (lineAt x v).toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change (lineAt x v (C t)).eval 0 = eval x (C t)
      simp [lineAt]
    · intro i
      change (lineAt x v (X i)).eval 0 = eval x (X i)
      simp [lineAt]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun he p

/-- The first coefficient of a line restriction is additive in the direction. -/
theorem coeff_one_lineAt_add [Finite σ] (x v w : σ → k) (p : MvPolynomial σ k) :
    (lineAt x (v + w) p).coeff 1 = (lineAt x v p).coeff 1 + (lineAt x w p).coeff 1 := by
  let _ := Fintype.ofFinite σ
  let P : Unit → MvPolynomial σ k := fun _ => p
  let J := TauCeti.jacobiMatrixAt P x
  have he (u : σ → k) : J.mulVec u () = (lineAt x u p).coeff 1 :=
    TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one P x u ()
  rw [← he (v + w), ← he v, ← he w, Matrix.mulVec_add, Pi.add_apply]

end MvPolynomial
