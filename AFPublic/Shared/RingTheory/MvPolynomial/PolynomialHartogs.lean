/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial extension from local fractions meeting every prime divisor

## Main declarations

* `isUnit_denominator_of_local_fractions`: a reduced denominator has no prime factor.
* `isInteger_of_locallyRegularOn`: the rational function is a polynomial.

This is the UFD algebra in the codimension-two section-extension step of companion
`moduli-theorem-4`. Scheme-theoretic pullback, rational trivialization and local fraction
presentations must still be constructed by the geometric application.
-/

@[expose] public section

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- A reduced fraction locally admitting a nonvanishing denominator at one point of every
prime divisor already has a unit denominator. No smoothness or sheaf theorem is assumed. -/
theorem isUnit_denominator_of_local_fractions (O : Set (σ → k))
    (hmeet : ∀ p : MvPolynomial σ k, Prime p → ∃ x ∈ O, eval x p = 0)
    (n d : MvPolynomial σ k) (hd : d ≠ 0) (hred : IsRelPrime n d)
    (hlocal : ∀ x ∈ O, ∃ a b : MvPolynomial σ k, eval x b ≠ 0 ∧ n * b = d * a) :
    IsUnit d := by
  by_contra hunit
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hd
  have hp' : Prime p := irreducible_iff_prime.mp hp
  obtain ⟨x, hx, hpx⟩ := hmeet p hp'
  obtain ⟨a, b, hb, he⟩ := hlocal x hx
  have hpb : ¬p ∣ b := by
    rintro ⟨q, rfl⟩
    exact hb (by rw [map_mul, hpx, zero_mul])
  have hpn : p ∣ n := (hp'.dvd_mul.mp (he.symm ▸ dvd_mul_of_dvd_left hpd a)).resolve_right hpb
  exact hp.not_isUnit (hred hpn hpd)

/-- The pointwise local-fraction consequence of being regular on the specified open set. -/
def LocallyRegularOn {K : Type*} [Field K] [Algebra (MvPolynomial σ k) K]
    (O : Set (σ → k)) (z : K) : Prop :=
  ∀ x ∈ O, ∃ a b : MvPolynomial σ k, eval x b ≠ 0 ∧
    z * algebraMap (MvPolynomial σ k) K b = algebraMap (MvPolynomial σ k) K a

/-- The algebraic Hartogs argument: local regularity on a set meeting every prime divisor
puts a rational function in the original polynomial ring. -/
theorem isInteger_of_locallyRegularOn {K : Type*} [Field K]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    (O : Set (σ → k))
    (hmeet : ∀ p : MvPolynomial σ k, Prime p → ∃ x ∈ O, eval x p = 0)
    (z : K) (hlocal : LocallyRegularOn O z) :
    IsLocalization.IsInteger (MvPolynomial σ k) z := by
  let A := MvPolynomial σ k
  have hg : z * algebraMap A K (IsFractionRing.den A z) =
      algebraMap A K (IsFractionRing.num A z) :=
    (IsFractionRing.num_mul_den_eq_num_iff_eq (A := A) (x := z) (y := z)).mpr rfl
  apply IsFractionRing.isInteger_of_isUnit_den
  apply isUnit_denominator_of_local_fractions O hmeet _ _
    (mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A z).property)
    (IsFractionRing.num_den_reduced A z)
  intro x hx
  obtain ⟨a, b, hb, he⟩ := hlocal x hx
  refine ⟨a, b, hb, ?_⟩
  apply IsFractionRing.injective A K
  simp only [map_mul]
  rw [← hg, ← he]
  ring

/-- A rational function regular and invertible on a set meeting all prime divisors
is a nonzero constant. The geometric application supplies both local presentations. -/
theorem eq_constant_of_locallyRegularOn_inv {K : Type*} [Field K]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    (O : Set (σ → k))
    (hmeet : ∀ p : MvPolynomial σ k, Prime p → ∃ x ∈ O, eval x p = 0)
    (z : K) (hz : z ≠ 0) (hlocal : LocallyRegularOn O z)
    (hinv : LocallyRegularOn O z⁻¹) :
    ∃ c : kˣ, z = algebraMap (MvPolynomial σ k) K (C (c : k)) := by
  obtain ⟨p, hp⟩ := isInteger_of_locallyRegularOn O hmeet z hlocal
  obtain ⟨q, hq⟩ := isInteger_of_locallyRegularOn O hmeet z⁻¹ hinv
  have hpq : p * q = 1 := by
    apply IsFractionRing.injective (MvPolynomial σ k) K
    rw [map_mul, hp, hq, mul_inv_cancel₀ hz, map_one]
  have hu : IsUnit p := isUnit_iff_dvd_one.mpr ⟨q, hpq.symm⟩
  obtain ⟨r, hunit, he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  obtain ⟨c, hc⟩ := hunit
  refine ⟨c, ?_⟩
  rw [hc, ← he]
  exact hp.symm

end MvPolynomial
