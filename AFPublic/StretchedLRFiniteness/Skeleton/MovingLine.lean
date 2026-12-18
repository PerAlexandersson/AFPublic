/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankQuadratic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic

/-!
# Schofield matrix and target-line evaluation over an extension field

For `local-extension-blocks-and-residues`, identify the specialized
polynomial matrix with the differential of the extended source.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {k Q : Type} [Field k] [Algebra ℂ k] [Quiver.{0} Q] {a b : Q → ℕ}

private theorem aeval_rightSpecialization_comp {R : Type} [CommRing R] [Algebra ℂ R]
    (A : CoordRep ℂ Q a) (y : RepVar b → R) (p : MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :
    aeval (R := ℂ) y (rightSpecialization A p) =
      aeval (Sum.elim (algebraMap ℂ R ∘ arrowCoords a a ℂ A) y) p := by
  change (aeval (R := ℂ) y).toRingHom (rightSpecialization A p) = _
  rw [rightSpecialization, map_eval₂Hom, aeval_eq_eval₂Hom]
  apply eval₂Hom_congr
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> simp
  · rfl

variable [Fintype Q]

/-- Evaluating the right Schofield matrix over an extension field extends
the fixed source by applying the scalar map to its arrow coordinates. -/
theorem aeval_rightSchofieldMatrix (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep ℂ Q a) (B : CoordRep k Q b) :
    (rightSchofieldMatrix τ A).map (aeval (R := ℂ) (arrowCoords b b k B)) =
      (diffMatrix
        ((arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ A)) B).submatrix
          id τ := by
  let V : CoordRep k Q a := (arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ A)
  have hV : arrowCoords a a k V = algebraMap ℂ k ∘ arrowCoords a a ℂ A :=
    LinearEquiv.apply_symm_apply _ _
  change _ = (diffMatrix V B).submatrix id τ
  erw [diffMatrix_eq_aeval V B]
  apply Matrix.ext
  intro i j
  change aeval (R := ℂ) (arrowCoords b b k B)
      (rightSpecialization A (diffMatrixPoly a b i (τ j))) =
    aeval (coords V B) (diffMatrixPoly a b i (τ j))
  rw [aeval_rightSpecialization_comp, coords, hV]

variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- The same evaluation on an affine target line is the target determinant
line at the source extended to the coefficient field. -/
theorem aeval_rightSchofieldMatrix_det_line (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep ℂ Q a) (B Y : CoordRep k Q b) :
    aeval (R := ℂ) (fun j ↦
      Polynomial.C (arrowCoords b b k B j) + Polynomial.X * Polynomial.C (arrowCoords b b k Y j))
      (rightSchofieldMatrix τ A).det =
      targetDetLine τ
        ((arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ A)) B Y := by
  let V : CoordRep k Q a := (arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ A)
  let y (j : RepVar b) :=
    Polynomial.C (arrowCoords b b k B j) + Polynomial.X * Polynomial.C (arrowCoords b b k Y j)
  change aeval (R := ℂ) y (rightSchofieldMatrix τ A).det = targetDetLine τ V B Y
  rw [rightSchofieldMatrix_det]
  change aeval (R := ℂ) y (rightSpecialization A (schofieldDetPoly a b τ)) = _
  have hV : arrowCoords a a k V = algebraMap ℂ k ∘ arrowCoords a a ℂ A :=
    LinearEquiv.apply_symm_apply _ _
  have hc : (algebraMap ℂ (Polynomial k) ∘ arrowCoords a a ℂ A) =
      fun i ↦ Polynomial.C (arrowCoords a a k V i) := by
    funext i
    calc
      _ = Polynomial.C (algebraMap ℂ k (arrowCoords a a ℂ A i)) :=
        Polynomial.algebraMap_apply _
      _ = _ := congrArg Polynomial.C (congrFun hV i).symm
  rw [aeval_rightSpecialization_comp, hc]
  rfl

end StretchedLRFiniteness.Skeleton
