/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! # Relations of stationary ratios on a polynomial line -/

public section

namespace MvPolynomial

/-- Relations among constant ratios on a polynomial line hold after any
specialization preserving its equations and inverting their denominator. -/
theorem ker_aeval_ratios_le {R S k : Type} [CommRing R] [CommRing S] [Field k] [CharZero k]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] Polynomial k) (ψ : R →ₐ[ℚ] S)
    (h : RingHom.ker φ.toRingHom ≤ RingHom.ker ψ.toRingHom) {ι : Type}
    (G : ι → R) (d : R) (x : ι → k) (y : ι → S)
    (hG : ∀ i, φ (G i) = φ d * Polynomial.C (x i))
    (hy : ∀ i, ψ (G i) = ψ d * y i) (hu : IsUnit (ψ d)) :
    RingHom.ker (aeval (R := ℚ) x).toRingHom ≤ RingHom.ker (aeval (R := ℚ) y).toRingHom := by
  have hl (p : MvPolynomial ι ℚ) : ∃ (n : ℕ) (a : R),
      φ a = (φ d) ^ n * Polynomial.C (aeval x p) ∧ ψ a = (ψ d) ^ n * aeval y p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, algebraMap ℚ R c, ?_, ?_⟩
      · rw [φ.commutes, pow_zero, one_mul, aeval_C, Polynomial.algebraMap_apply]
      · rw [ψ.commutes, pow_zero, one_mul, aeval_C]
    | add p q hp hq =>
      obtain ⟨m, a, hφa, hψa⟩ := hp
      obtain ⟨n, b, hφb, hψb⟩ := hq
      refine ⟨m + n, d ^ n * a + d ^ m * b, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, hφa, hφb, pow_add]
        ring
      · simp only [map_add, map_mul, map_pow, hψa, hψb, pow_add]
        ring
    | mul_X p i hp =>
      obtain ⟨n, a, hφa, hψa⟩ := hp
      refine ⟨n + 1, a * G i, ?_, ?_⟩
      · simp only [map_mul, hφa, hG, aeval_X, pow_succ]
        ring
      · simp only [map_mul, hψa, hy, aeval_X, pow_succ]
        ring
  intro p hp
  change aeval (R := ℚ) x p = 0 at hp
  change aeval (R := ℚ) y p = 0
  obtain ⟨n, a, hφa, hψa⟩ := hl p
  have hz : φ a = 0 := by rw [hφa, hp, map_zero, mul_zero]
  have hw : ψ a = 0 := RingHom.mem_ker.mp (h (RingHom.mem_ker.mpr hz))
  apply (hu.pow n).mul_right_injective
  change (ψ d) ^ n * aeval (R := ℚ) y p = (ψ d) ^ n * 0
  rw [← hψa, hw, mul_zero]

end MvPolynomial
