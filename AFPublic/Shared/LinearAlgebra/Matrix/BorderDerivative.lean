/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! # The determinant derivative at a vanishing first column -/

public section

namespace Matrix

open Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The other columns may vary arbitrarily; their derivatives contribute zero
because the central first column vanishes. -/
theorem coeff_one_det_of_zero_first_column
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R))
    (M : Matrix (Fin (n + 1)) (Fin n) R)
    (hzero : ∀ i, (A i 0).coeff 0 = 0)
    (hM : ∀ i j, (A i j.succ).coeff 0 = M i j) :
    A.det.coeff 1 = ∑ i, (A i 0).coeff 1 * signedMaximalMinor M i := by
  let q : Fin (n + 1) → Polynomial R := fun i => (A i 0).divX
  let B := A.updateCol 0 q
  have hA : A = A.updateCol 0 ((X : Polynomial R) • q) := by
    apply Matrix.ext
    intro i j
    by_cases hj : j = 0
    · subst j
      simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, q]
      have he := X_mul_divX_add (A i 0)
      simpa only [hzero, map_zero, add_zero] using he.symm
    · rw [Matrix.updateCol_ne hj]
  have hd : A.det = X * B.det := by
    calc
      A.det = (A.updateCol 0 ((X : Polynomial R) • q)).det := congrArg Matrix.det hA
      _ = X * B.det := Matrix.det_updateCol_smul A 0 X q
  have hB : B.map Polynomial.constantCoeff = borderColumn M (fun i => (A i 0).coeff 1) := by
    apply Matrix.ext
    intro i j
    cases j using Fin.cases with
    | zero => simp [B, q, borderColumn, coeff_divX]
    | succ j => simp [B, borderColumn, hM]
  have he : Polynomial.constantCoeff B.det = (B.map Polynomial.constantCoeff).det :=
    Polynomial.constantCoeff.map_det B
  rw [hd, Polynomial.coeff_X_mul]
  change Polynomial.constantCoeff B.det = _
  rw [he, hB, det_borderColumn]

/-- The coefficient factor is retained exactly through differentiation. Its
independence from any extension coordinates must be established separately. -/
theorem coeff_one_constant_mul_det_of_zero_first_column
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R))
    (M : Matrix (Fin (n + 1)) (Fin n) R) (u : R)
    (hzero : ∀ i, (A i 0).coeff 0 = 0)
    (hM : ∀ i j, (A i j.succ).coeff 0 = M i j) :
    (Polynomial.C u * A.det).coeff 1 =
      u * ∑ i, (A i 0).coeff 1 * signedMaximalMinor M i := by
  rw [Polynomial.coeff_C_mul, coeff_one_det_of_zero_first_column A M hzero hM]

end Matrix
