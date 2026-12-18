/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! # Multiplicity along a Jacobian divisor with a rational inverse -/

public section

namespace MvPolynomial

open scoped Matrix

/-- When the map recovers the source coordinates rationally along a Jacobian divisor,
every pulled-back equation vanishing along that divisor has multiplicity at least two. -/
theorem sq_dvd_aeval_of_dvd_jacobian_and_inverse {k σ ι : Type} [Field k]
    [Fintype ι] [DecidableEq ι] [Finite σ] (P : ι → MvPolynomial σ k) (e : ι ≃ σ)
    {D : MvPolynomial σ k} (hD : Irreducible D) (hJ : D ∣ polynomialJacobianMinor P e)
    (g : MvPolynomial ι k) (hg : D ∣ aeval P g)
    (hinv : ∀ i : σ, ∃ u v : MvPolynomial ι k,
      ¬ D ∣ aeval P v ∧ D ∣ X i * aeval P v - aeval P u) : D ^ 2 ∣ aeval P g := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span {D}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hD.ne_zero).mpr hD.prime
  let φ := primeGenericPointHom I
  have hzero (q : MvPolynomial σ k) : φ q = 0 ↔ D ∣ q :=
    (primeGenericPoint_eq_zero_iff I q).trans Ideal.mem_span_singleton
  have hzD : φ D = 0 := (hzero D).mpr dvd_rfl
  let J : Matrix ι ι (MvPolynomial σ k) := Matrix.of fun i j ↦ pderiv (e i) (P j)
  have hdet : (φ.mapMatrix J).det = 0 := by
    rw [← φ.map_det]
    exact (hzero J.det).mpr hJ
  obtain ⟨w, hw, hkernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hann (j : ι) : ∑ i, w i * φ (pderiv (e i) (P j)) = 0 :=
    congrFun hkernel j
  let δ (q : MvPolynomial σ k) := ∑ i, w i * φ (pderiv (e i) q)
  have hmul (p q : MvPolynomial σ k) : δ (p * q) = δ p * φ q + φ p * δ q := by
    dsimp only [δ]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring
  have hsub (p q : MvPolynomial σ k) : δ (p - q) = δ p - δ q := by
    simp only [δ, map_sub, mul_sub, Finset.sum_sub_distrib]
  have hX (i : ι) : δ (X (e i)) = w i := by
    dsimp only [δ]
    rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self, map_one, mul_one]
    · intro j _ hj
      rw [pderiv_X_of_ne (fun he ↦ hj (e.injective he).symm), map_zero, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  have hkill (q : MvPolynomial ι k) : δ (aeval P q) = 0 := by
    simp only [δ, pderiv_aeval, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc
      _ = φ (aeval P (pderiv j q)) * ∑ i, w i * φ (pderiv (e i) (P j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = 0 := by rw [hann j, mul_zero]
  obtain ⟨r, hr⟩ := hg
  rw [hr, pow_two]
  apply mul_dvd_mul_left
  by_contra hn
  have hprod : δ D * φ r = 0 := by
    simpa only [hkill, hmul, hzD, zero_mul, add_zero] using (congrArg δ hr).symm
  have hd : δ D = 0 := (mul_eq_zero.mp hprod).resolve_right (fun hz ↦ hn ((hzero r).mp hz))
  apply hw
  funext i
  obtain ⟨u, v, hv, t, ht⟩ := hinv (e i)
  have hi : w i * φ (aeval P v) = 0 := by
    simpa only [hsub, hmul, hkill, hX, hd, hzD, mul_zero, zero_mul, add_zero, sub_zero]
      using congrArg δ ht
  exact (mul_eq_zero.mp hi).resolve_right (fun hz ↦ hv ((hzero _).mp hz))

end MvPolynomial
