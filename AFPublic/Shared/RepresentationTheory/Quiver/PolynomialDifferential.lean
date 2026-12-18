/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! # Polynomial substitutions in the universal Hom differential -/

public section

namespace Quiver.RepSpace

variable {Q : Type*} [Quiver Q] [Fintype Q]
  {d e : Q → ℕ} {R σ : Type*} [CommRing R]

open scoped Classical in
/-- Substitute arbitrary ring-valued arrow coordinates into the universal differential. -/
theorem eval₂_diffMatrixPoly (A : RepVar d → R) (B : RepVar e → R) :
    (diffMatrixPoly d e).map (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim A B)) =
      LinearMap.toMatrix' (matrixDifferential d e R
        (fun i j a r s ↦ A ⟨⟨i, j, a⟩, r, s⟩)
        (fun i j a r s ↦ B ⟨⟨i, j, a⟩, r, s⟩)) := by
  classical
  refine Matrix.ext fun a c ↦ ?_
  rcases a with ⟨⟨i, j, arrow⟩, r, s⟩
  simp [diffMatrixPoly, LinearMap.toMatrix'_apply, matrixDifferential,
    Pi.single_apply, apply_ite]

open scoped Classical in
/-- The source contribution is affine linear, in the same fixed vertex and arrow bases. -/
theorem matrixDifferential_affine_source (A : RepVar d → R) (B : RepVar e → R)
    (L : RepVar d → MvPolynomial σ R) :
    LinearMap.toMatrix' (matrixDifferential d e (MvPolynomial σ R)
      (fun i j a r s ↦ MvPolynomial.C (A ⟨⟨i, j, a⟩, r, s⟩) + L ⟨⟨i, j, a⟩, r, s⟩)
      (fun i j a r s ↦ MvPolynomial.C (B ⟨⟨i, j, a⟩, r, s⟩))) =
      (LinearMap.toMatrix' (matrixDifferential d e R
        (fun i j a r s ↦ A ⟨⟨i, j, a⟩, r, s⟩)
        (fun i j a r s ↦ B ⟨⟨i, j, a⟩, r, s⟩))).map MvPolynomial.C +
      (Matrix.of fun (a : AIdx d e) (c : VIdx d e) ↦ -∑ j : Fin (d a.1.2.1),
        MvPolynomial.C ((Pi.single c 1 : VIdx d e → R) ⟨a.1.2.1, a.2.1, j⟩) *
          L ⟨a.1, j, a.2.2⟩) := by
  refine Matrix.ext fun a c ↦ ?_
  rcases a with ⟨⟨i, j, arrow⟩, r, s⟩
  simp only [LinearMap.toMatrix'_apply, matrixDifferential, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply, map_sub, map_sum, map_mul,
    Pi.single_apply, apply_ite, map_one, map_zero, mul_add, Finset.sum_add_distrib]
  ring

end Quiver.RepSpace
