/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.JacobianRamification
public import Mathlib.Algebra.Squarefree.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic

/-!
# Multiplicities over a prime divisor

For a polynomial map in characteristic zero between affine spaces of
equal dimension, a multiplicity of at least `n+1` in the pullback of a
prime divisor forces multiplicity at least `n` in the Jacobian along
any prime mapping dominantly to that divisor.
-/

public section

namespace MvPolynomial

variable {k σ ι : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
  {f : ι → MvPolynomial σ k} {p : MvPolynomial ι k} {d : MvPolynomial σ k}

/-- We express dominance on the divisor by contraction of its principal prime. -/
theorem pow_dvd_jacobian_of_pow_succ_dvd (e : ι ≃ σ)
    (hp : Irreducible p) (hd : Irreducible d)
    (hc : ∀ q, d ∣ aeval f q → p ∣ q)
    (n : ℕ) (h : d ^ (n + 1) ∣ aeval f p) :
    d ^ n ∣ polynomialJacobianMinor f e := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_irreducible hp
  have hn : ¬ d ∣ aeval f (pderiv j p) :=
    fun hq ↦ not_dvd_pderiv_of_ne_zero j hj (hc _ hq)
  apply hd.prime.pow_dvd_of_dvd_mul_right n hn
  refine dvd_polynomialJacobianMinor_of_dvd_pderiv f e p _ ?_ j
  intro i
  obtain ⟨r, hr⟩ := h
  rw [hr, pderiv_mul, pderiv_pow, Nat.add_sub_cancel]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ n)) _

/-- Along a noncontracted divisor, a squarefree Jacobian excludes triple roots. -/
theorem not_cube_dvd_of_squarefree_jacobian (e : ι ≃ σ)
    (hp : Irreducible p) (hd : Irreducible d)
    (hc : ∀ q, d ∣ aeval f q → p ∣ q)
    (hs : Squarefree (polynomialJacobianMinor f e)) :
    ¬ d ^ 3 ∣ aeval f p := by
  intro h
  have hn := pow_dvd_jacobian_of_pow_succ_dvd e hp hd hc 2 h
  rw [sq] at hn
  exact hd.not_isUnit (hs d hn)

end MvPolynomial
