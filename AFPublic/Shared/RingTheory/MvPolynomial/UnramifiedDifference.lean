/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-! # The Jacobian of two maps with a common specialization -/

public section

namespace MvPolynomial

open scoped Matrix

/-- A normalized difference which is nonzero on a coordinate gives a nonzero
tangent vector at the common specialization. If the two maps agree on a polynomial
family of the same size, its Jacobian determinant vanishes there. -/
theorem jacobian_eq_zero_of_normalized_difference {k σ ι A K : Type}
    [Field k] [CommRing A] [IsDomain A] [Field K] [Fintype ι] [DecidableEq ι] [Finite σ]
    (P : ι → MvPolynomial σ k) (e : ι ≃ σ)
    (p q : MvPolynomial σ k →+* A) (hs : ∀ t, p (C t) = q (C t))
    (hp : ∀ i, p (P i) = q (P i)) (r : A →+* K) (hr : ∀ f, r (p f) = r (q f))
    (δ : A) (hδ : δ ≠ 0) (Δ : MvPolynomial σ k → A)
    (hΔ : ∀ f, p f - q f = δ * Δ f) (hn : ∃ i, Δ (X i) = 1) :
    r (p (polynomialJacobianMinor P e)) = 0 := by
  have hzero (f : MvPolynomial σ k) (h : p f = q f) : Δ f = 0 := by
    apply mul_left_cancel₀ hδ
    rw [← hΔ, h, sub_self, mul_zero]
  have hΔadd (f g : MvPolynomial σ k) : Δ (f + g) = Δ f + Δ g := by
    apply mul_left_cancel₀ hδ
    rw [← hΔ (f + g), mul_add, ← hΔ f, ← hΔ g, map_add, map_add]
    ring
  have hΔmul (f g : MvPolynomial σ k) : Δ (f * g) = Δ f * q g + p f * Δ g := by
    apply mul_left_cancel₀ hδ
    calc
      _ = (p f - q f) * q g + p f * (p g - q g) := by
        rw [← hΔ (f * g), map_mul, map_mul]
        ring
      _ = _ := by
        rw [hΔ f, hΔ g]
        ring
  let φ := r.comp p
  let D (f : MvPolynomial σ k) := r (Δ f)
  let w (i : ι) := D (X (e i))
  have hDadd (f g : MvPolynomial σ k) : D (f + g) = D f + D g := by
    simp only [D, hΔadd, map_add]
  have hDmul (f g : MvPolynomial σ k) : D (f * g) = D f * φ g + φ f * D g := by
    simp only [D, φ, hΔmul, map_add, map_mul, RingHom.comp_apply, hr g]
  have hX (i : σ) : (∑ j, w j * φ (pderiv (e j) (X i))) = D (X i) := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self, map_one, mul_one]
    · intro j _ hj
      rw [pderiv_X_of_ne (fun he ↦ hj (e.injective he).symm), map_zero, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  have hder (f : MvPolynomial σ k) : D f = ∑ i, w i * φ (pderiv (e i) f) := by
    induction f using MvPolynomial.induction_on with
    | C t => simp only [D, hzero _ (hs t), pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
    | add f g hf hg =>
      simp only [hDadd, hf, hg, map_add, mul_add, Finset.sum_add_distrib]
    | mul_X f i hf =>
      rw [hDmul, hf, ← hX i, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderiv_mul, map_add, map_mul, map_mul]
      ring
  have hw : w ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    intro hz
    have h := congrFun hz (e.symm i)
    change r (Δ (X (e (e.symm i)))) = 0 at h
    rw [e.apply_symm_apply, hi, map_one] at h
    exact one_ne_zero h
  let J : Matrix ι ι (MvPolynomial σ k) := Matrix.of fun i j ↦ pderiv (e i) (P j)
  have hk : w ᵥ* φ.mapMatrix J = 0 := by
    funext j
    change (∑ i, w i * φ (pderiv (e i) (P j))) = 0
    rw [← hder]
    change r (Δ (P j)) = 0
    rw [hzero _ (hp j), map_zero]
  have hz := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw, hk⟩
  exact (φ.map_det J).trans hz

end MvPolynomial
