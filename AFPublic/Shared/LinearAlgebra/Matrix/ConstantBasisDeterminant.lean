/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.ConnectingPivots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Constant determinant prefactors over extension polynomial rings -/

public section

noncomputable section

namespace Matrix

/-- The comparison factor lies in `Fˣ`, even when `R` contains all extension
parameters and further deformation parameters. Both basis matrices are over `F`. -/
theorem exists_constant_unit_det_basis_change {F R ι : Type*} [Field F] [CommRing R]
    [Fintype ι] [DecidableEq ι] (c : F →+* R)
    (P Q : Matrix ι ι F) (hP : IsUnit P) (hQ : IsUnit Q) :
    ∃ u : Fˣ, ∀ A : Matrix ι ι R,
      A.det = c (u : F) * (P.map c * A * Q.map c).det := by
  have hne : P.det * Q.det ≠ 0 := mul_ne_zero
    ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ).ne_zero
  let u : Fˣ := (Units.mk0 (P.det * Q.det) hne)⁻¹
  refine ⟨u, fun A => ?_⟩
  have hp : (P.map c).det = c P.det := (c.map_det P).symm
  have hq : (Q.map c).det = c Q.det := (c.map_det Q).symm
  rw [Matrix.det_mul, Matrix.det_mul, hp, hq]
  symm
  calc
    _ = c ((u : F) * (P.det * Q.det)) * A.det := by rw [map_mul, map_mul]; ring
    _ = A.det := by
      simp only [u, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hne,
        map_one, one_mul]

/-- Applying the comparison over `R[ε]` and taking its linear coefficient
retains exactly the same field scalar. -/
theorem exists_constant_unit_coeff_one_basis_change {F R ι : Type*}
    [Field F] [CommRing R] [Fintype ι] [DecidableEq ι] (c : F →+* R)
    (P Q : Matrix ι ι F) (hP : IsUnit P) (hQ : IsUnit Q) :
    ∃ u : Fˣ, ∀ A : Matrix ι ι (Polynomial R),
      A.det.coeff 1 = c (u : F) *
        (P.map (Polynomial.C.comp c) * A * Q.map (Polynomial.C.comp c)).det.coeff 1 := by
  obtain ⟨u, hu⟩ := exists_constant_unit_det_basis_change (Polynomial.C.comp c) P Q hP hQ
  refine ⟨u, fun A => ?_⟩
  have h := congrArg (fun p : Polynomial R => p.coeff 1) (hu A)
  simpa only [RingHom.comp_apply, Polynomial.coeff_C_mul] using h

end Matrix
