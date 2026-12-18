/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FirstVariation
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import Mathlib.Tactic.LinearCombination

/-!
# Detecting a first-variation minor in coordinate directions

If two directions give a nonzero minor of first variations, two coordinate
directions already do so.
-/

public section

namespace MvPolynomial

variable {σ k : Type} [Field k]

private theorem coeff_one_lineAt_eq_sum [Fintype σ] [DecidableEq σ]
    (x v : σ → k) (p : MvPolynomial σ k) :
    (lineAt x v p).coeff 1 = ∑ i, (lineAt x (Pi.single i 1) p).coeff 1 * v i := by
  let P : Unit → MvPolynomial σ k := fun _ => p
  let J := TauCeti.jacobiMatrixAt P x
  have he (u : σ → k) : J.mulVec u () = (lineAt x u p).coeff 1 :=
    TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one P x u ()
  have hi (i : σ) : (lineAt x (Pi.single i 1) p).coeff 1 = J () i := by
    rw [← he, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← he v]
  simp only [Matrix.mulVec, dotProduct, hi]

/-- A nonzero minor of two first variations exists on a pair of coordinate directions. -/
theorem exists_lineAt_minor [Finite σ] [DecidableEq σ] (x y z : σ → k)
    {f g : MvPolynomial σ k}
    (hi : (lineAt x y f).coeff 1 * (lineAt x z g).coeff 1 ≠
        (lineAt x z f).coeff 1 * (lineAt x y g).coeff 1) :
    ∃ i j : σ, (lineAt x (Pi.single i 1) f).coeff 1 * (lineAt x (Pi.single j 1) g).coeff 1 ≠
      (lineAt x (Pi.single j 1) f).coeff 1 * (lineAt x (Pi.single i 1) g).coeff 1 := by
  let _ := Fintype.ofFinite σ
  by_contra! h
  apply hi
  rw [coeff_one_lineAt_eq_sum x y f, coeff_one_lineAt_eq_sum x z g,
    coeff_one_lineAt_eq_sum x z f, coeff_one_lineAt_eq_sum x y g,
    Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (y i * z j) * h i j

end MvPolynomial
