/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import AFPublic.Shared.RingTheory.MvPolynomial.FirstVariation
import AFPublic.Shared.RingTheory.MvPolynomial.MixedLine
import Mathlib.Tactic.LinearCombination

/-! # Gradient minors detected by a split quadratic coefficient -/

public section

namespace MvPolynomial

/-- A split nonzero quadratic restriction detects two independent gradient variations.
This gives the gradient test in `local-lemma-4`. -/
theorem exists_gradient_minor_of_split {σ k : Type} [Finite σ] [Field k]
    (x y z : σ → k) (p : MvPolynomial σ k) (u : kˣ)
    (h : ∀ s t : k, (lineAt x (s • y + t • z) p).coeff 2 = u.val * (s * t)) :
    ∃ i j : σ, (lineAt x y (pderiv i p)).coeff 1 * (lineAt x z (pderiv j p)).coeff 1 ≠
      (lineAt x z (pderiv i p)).coeff 1 * (lineAt x y (pderiv j p)).coeff 1 := by
  let : Fintype σ := Fintype.ofFinite σ
  let q (v : σ → k) := (lineAt x v p).coeff 2
  let g (v : σ → k) (i : σ) := (lineAt x v (pderiv i p)).coeff 1
  have hq (s t : k) : q (s • y + t • z) = u.val * (s * t) := h s t
  have hpol (v w : σ → k) : q (v + w) - q v - q w = ∑ i, v i * g w i :=
    mixed_line_eq_sum x v w p
  have hy : q y = 0 := by
    simpa only [one_smul, zero_smul, add_zero, mul_zero] using hq 1 0
  have hz : q z = 0 := by
    simpa only [one_smul, zero_smul, zero_add, zero_mul, mul_zero] using hq 0 1
  have h2y : q (y + y) = 0 := by
    simpa only [two_smul, zero_smul, add_zero, mul_zero] using hq 2 0
  have h2z : q (z + z) = 0 := by
    simpa only [two_smul, zero_smul, zero_add, zero_mul, mul_zero] using hq 0 2
  have hyz : q (y + z) = u.val := by
    simpa only [one_smul, mul_one] using hq 1 1
  have hYY : ∑ i, y i * g y i = 0 := by rw [← hpol y y, h2y, hy, sub_zero, sub_zero]
  have hZZ : ∑ i, z i * g z i = 0 := by rw [← hpol z z, h2z, hz, sub_zero, sub_zero]
  have hYZ : ∑ i, y i * g z i = u.val := by rw [← hpol y z, hyz, hy, hz, sub_zero, sub_zero]
  have hZY : ∑ i, z i * g y i = u.val := by
    rw [← hpol z y, add_comm z y, hyz, hz, hy, sub_zero, sub_zero]
  by_contra! hmin
  change ∀ i j, g y i * g z j = g z i * g y j at hmin
  have he : (∑ i, y i * g y i) * (∑ j, z j * g z j) =
      (∑ i, y i * g z i) * (∑ j, z j * g y j) := by
    rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (y i * z j) * hmin i j
  rw [hYY, hZZ, hYZ, hZY, zero_mul] at he
  exact (mul_ne_zero u.ne_zero u.ne_zero) he.symm

end MvPolynomial
