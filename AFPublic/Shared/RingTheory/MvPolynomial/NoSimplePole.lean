/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Vanishing of the residue of a simple-pole expression

If the pullback of a defining equation is divisible by the square of a divisor,
every regular expression of the displayed simple-pole form has zero residue.
-/

public section

namespace MvPolynomial

/-- Cancel the common base factor until the denominator has nonzero residue. -/
theorem residue_eq_zero_of_double_factor {k N K σ ι : Type*} [Field k] [Field N] [Field K]
    (P : ι → MvPolynomial σ k) {D : MvPolynomial σ k} {g : MvPolynomial ι k}
    (_hD : Irreducible D) (hg : Irreducible g) (hc : ∀ q, D ∣ aeval P q ↔ g ∣ q)
    (h₂ : D ^ 2 ∣ aeval P g) (A : Subring N) (r : A →+* K) (p : MvPolynomial σ k →+* A)
    (hn : p D ≠ 0) (hd : ∀ q, r (p q) = 0 ↔ D ∣ q) (u : A) (v w : MvPolynomial ι k)
    (hu : (u : N) = (p D : N) * ((p (aeval P v) : N) / (p (aeval P w) : N))) : r u = 0 := by
  classical
  have hD₀ : r (p D) = 0 := (hd D).mpr dvd_rfl
  have hWF : WellFounded (α := MvPolynomial ι k) DvdNotUnit := wellFounded_dvdNotUnit
  revert v
  induction w using hWF.induction with
  | h w ih =>
    intro v hu
    by_cases hw : p (aeval P w) = 0
    · have hzero : u = 0 := Subtype.ext (by simpa [hw] using hu)
      rw [hzero, map_zero]
    have hwN : (p (aeval P w) : N) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    have hmul : u * p (aeval P w) = p D * p (aeval P v) := by
      apply Subtype.ext
      change (u : N) * (p (aeval P w) : N) = (p D : N) * (p (aeval P v) : N)
      rw [hu, mul_assoc, div_mul_cancel₀ _ hwN]
    by_cases hwres : r (p (aeval P w)) ≠ 0
    · have hzero := congrArg r hmul
      rw [map_mul, map_mul, hD₀, zero_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hwres
    obtain ⟨w', hw'⟩ := (hc w).mp ((hd _).mp (not_ne_iff.mp hwres))
    have hwp : p (aeval P w) = p (aeval P g) * p (aeval P w') := by
      rw [hw', map_mul, map_mul]
    have hprod_ne : p (aeval P g) * p (aeval P w') ≠ 0 := hwp ▸ hw
    have hgN : (p (aeval P g) : N) ≠ 0 := fun h ↦ left_ne_zero_of_mul hprod_ne (Subtype.ext h)
    have hw'₀ : w' ≠ 0 := fun h ↦ right_ne_zero_of_mul hprod_ne (by simp [h])
    obtain ⟨a, ha⟩ := h₂
    have hgp : p (aeval P g) = p D * p D * p a := by rw [ha, map_mul, map_pow, pow_two]
    have hcancel : p (aeval P v) = p D * (u * p a * p (aeval P w')) := by
      apply mul_left_cancel₀ hn
      rw [← hmul, hwp, hgp]
      ac_rfl
    have hvres : r (p (aeval P v)) = 0 := by rw [hcancel, map_mul, hD₀, zero_mul]
    obtain ⟨v', hv'⟩ := (hc v).mp ((hd _).mp hvres)
    have hvp : p (aeval P v) = p (aeval P g) * p (aeval P v') := by
      rw [hv', map_mul, map_mul]
    have hu' : (u : N) = (p D : N) * ((p (aeval P v') : N) / (p (aeval P w') : N)) := by
      rw [hvp, hwp] at hu
      change (u : N) = (p D : N) *
        (((p (aeval P g) : N) * (p (aeval P v') : N)) /
          ((p (aeval P g) : N) * (p (aeval P w') : N))) at hu
      rwa [mul_div_mul_left _ _ hgN] at hu
    have hstep : DvdNotUnit w' w := by
      refine ⟨hw'₀, g, hg.not_isUnit, ?_⟩
      change w = w' * g
      rw [hw', mul_comm g w']
    exact ih w' hstep v' hu'

end MvPolynomial
