/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Prime.Defs
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# A simple prime factor has a nonzero normal determinant derivative

## Main declarations

* `MvPolynomial.exists_pderiv_ne_zero_of_irreducible`: characteristic-zero prime equations
  have a nonzero partial derivative.
* `MvPolynomial.exists_not_dvd_pderiv_of_simple_factor`: multiplicity one gives a derivative
  nonzero modulo the prime, before choosing a point.

Source: companion `local-extension-blocks-and-residues`, generic corank one on the
integral test divisors. Degree lowering uses Tau Ceti d91980bd, `Algebra/MvPolynomial/PDeriv`.
-/

public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k] [CharZero k]

/-- In characteristic zero, a polynomial with all partial derivatives zero is constant. -/
theorem eq_C_of_forall_pderiv_eq_zero (f : MvPolynomial σ k)
    (hf : ∀ i, pderiv i f = 0) : f = C (f.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · rw [coeff_C_of_ne_zero hd]
    have hex : ∃ i, d i ≠ 0 := by
      by_contra! h
      exact hd (Finsupp.ext h)
    obtain ⟨i, hi⟩ := hex
    let e := d - Finsupp.single i 1
    have he : e + Finsupp.single i 1 = d := by
      apply tsub_add_cancel_of_le
      exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hc := congrArg (fun p : MvPolynomial σ k ↦ p.coeff e) (hf i)
    rw [coeff_pderiv, he] at hc
    have hn : (↑(e i) : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
    exact (mul_eq_zero.mp hc).resolve_right hn

/-- An irreducible equation is nonconstant, so some partial derivative is nonzero. -/
theorem exists_pderiv_ne_zero_of_irreducible {f : MvPolynomial σ k}
    (hf : Irreducible f) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! h
  have he := eq_C_of_forall_pderiv_eq_zero f h
  have hc : f.coeff 0 ≠ 0 :=
    fun hz ↦ hf.ne_zero (by rw [he, hz, map_zero])
  exact hf.not_isUnit (he ▸ hc.isUnit.map C)

omit [CharZero k] in
/-- A nonzero derivative has strictly smaller degree and cannot contain its equation. -/
theorem not_dvd_pderiv_of_ne_zero {f : MvPolynomial σ k} (i : σ)
    (hi : pderiv i f ≠ 0) : ¬ f ∣ pderiv i f := by
  intro hd
  have hle := totalDegree_le_of_dvd_of_isDomain hd hi
  have hdrop := totalDegree_pderiv_le i f
  have hfdeg : 0 < f.totalDegree := by
    by_contra! hz
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    exact hi (by rw [hc, pderiv_C])
  lia

/-- A simple prime factor of an equation has a partial derivative not divisible by
that prime. This is the algebraic generic smoothness needed for corank-one detection. -/
theorem exists_not_dvd_pderiv_of_simple_factor {f F : MvPolynomial σ k}
    (hf : Irreducible f) (hdiv : f ∣ F) (hsimple : ¬ f * f ∣ F) :
    ∃ i, ¬ f ∣ pderiv i F := by
  obtain ⟨g, rfl⟩ := hdiv
  have hfg : ¬ f ∣ g :=
    fun hd ↦ hsimple (mul_dvd_mul_left f hd)
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible hf
  refine ⟨i, fun hd ↦ ?_⟩
  have he : f ∣ pderiv i f * g := by
    have hh := dvd_sub hd (dvd_mul_right f (pderiv i g))
    simpa only [pderiv_mul, add_sub_cancel_right] using hh
  rcases hf.prime.dvd_or_dvd he with hd | hd
  · exact not_dvd_pderiv_of_ne_zero i hi hd
  · exact hfg hd

end MvPolynomial
