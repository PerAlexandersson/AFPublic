/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.MvPolynomial.Tower
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional

/-! # The linear coefficient at a point with zero gradient -/

public section

namespace MvPolynomial

/-- Every affine line through a point where the gradient vanishes
has zero linear coefficient in the restricted polynomial. -/
theorem coeff_one_eq_zero_of_gradient {σ K k : Type} [Finite σ] [Field K] [Field k]
    [Algebra K k] (x v : σ → k) (p : MvPolynomial σ K) (h : ∀ i, aeval x (pderiv i p) = 0) :
    (aeval (R := K) (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
      p).coeff 1 = 0 := by
  let : Fintype σ := Fintype.ofFinite σ
  let P : Unit → MvPolynomial σ k := fun _ ↦ map (algebraMap K k) p
  let z : σ → Polynomial k := fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  have hP (i : σ) : eval x (pderiv i (P ())) = 0 := by
    change eval x (pderiv i (map (algebraMap K k) p)) = 0
    rw [pderiv_map, eval_map]
    exact h i
  change (aeval (R := K) z p).coeff 1 = 0
  rw [← aeval_map_algebraMap k z p]
  change (aeval (R := k) z (P ())).coeff 1 = 0
  rw [← TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one P x v ()]
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, hP,
    zero_mul, Finset.sum_const_zero]

end MvPolynomial
