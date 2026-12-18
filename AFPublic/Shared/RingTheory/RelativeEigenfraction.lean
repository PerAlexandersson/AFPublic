/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic

/-! # Polynomial eigenvectors obtained from rational eigenfractions -/

public section

theorem relative_eigenfraction_power {R : Type*} [CommRing R] [IsDomain R]
    (F : R →+* R) (u v s c chi sigma : R) (A B : ℕ) (hv : v ≠ 0)
    (hfrac : F u * v = sigma * u * F v) (hs : F s = chi * s)
    (hc : s ^ B = v ^ A * c) :
    F (c * u ^ A) = (chi ^ B * sigma ^ A) * (c * u ^ A) := by
  apply mul_left_cancel₀ (pow_ne_zero A hv)
  calc
    v ^ A * F (c * u ^ A) = F c * (F u * v) ^ A := by
      rw [map_mul, map_pow, mul_pow]
      ring
    _ = F c * (sigma * u * F v) ^ A := by rw [hfrac]
    _ = sigma ^ A * u ^ A * F (v ^ A * c) := by
      rw [map_mul, map_pow]
      simp only [mul_pow]
      ring
    _ = sigma ^ A * u ^ A * (chi * s) ^ B := by rw [← hc, map_pow, hs]
    _ = v ^ A * ((chi ^ B * sigma ^ A) * (c * u ^ A)) := by
      rw [mul_pow, hc]
      ring
