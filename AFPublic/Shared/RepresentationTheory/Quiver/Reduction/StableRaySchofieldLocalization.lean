/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPrincipalJets
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield

/-! # Inverting the universal Schofield matrix on one principal open -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- The specialization fixing the source entries and retaining the target variables. -/
def rightSpecialization {a b : Q → ℕ} (A : CoordRep k Q a) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* MvPolynomial (RepVar b) k :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun i ↦ MvPolynomial.C (arrowCoords a a k A i)) MvPolynomial.X)

open Classical in
/-- The square polynomial Schofield matrix on the variable target. -/
def rightSchofieldMatrix {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) :
    Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) k) :=
  ((diffMatrixPoly a b).submatrix id tau).map (rightSpecialization A)

open Classical in
/-- The common denominator is exactly the already established semi-invariant. -/
theorem rightSchofieldMatrix_det {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) : (rightSchofieldMatrix tau A).det = schofieldPolyRight tau A :=
  ((rightSpecialization A).map_det ((diffMatrixPoly a b).submatrix id tau)).symm

open Classical in
omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluating the specialization gives the joint source-target evaluation. -/
theorem eval_rightSpecialization {a b : Q → ℕ} (A : CoordRep k Q a)
    (B : CoordRep k Q b) (p : MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :
    MvPolynomial.eval (arrowCoords b b k B) (rightSpecialization A p) =
      MvPolynomial.aeval (coords A B) p := by
  rw [rightSpecialization, MvPolynomial.map_eval₂Hom]
  congr 1
  ext i
  · simp
  · cases i <;> simp [coords]

open Classical in
omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The polynomial matrix specializes to the existing differential matrix,
with the identical square-index convention. -/
theorem eval_rightSchofieldMatrix {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    (rightSchofieldMatrix tau A).map (MvPolynomial.eval (arrowCoords b b k B)) =
      (diffMatrix A B).submatrix id tau := by
  rw [diffMatrix_eq_aeval]
  ext c d
  exact eval_rightSpecialization A B _

open Classical in
/-- The Schofield principal-open coordinate ring. -/
abbrev SchofieldPrincipalRing {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) := Localization.Away (schofieldPolyRight tau A)

open Classical in
/-- The universal Schofield matrix is a unit after inverting its determinant. -/
def localSchofieldUnit {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) :
    Matrix.GeneralLinearGroup (AIdx a b) (SchofieldPrincipalRing tau A) :=
  Matrix.GeneralLinearGroup.mk''
    ((rightSchofieldMatrix tau A).map (algebraMap _ (SchofieldPrincipalRing tau A))) (by
      change IsUnit (((algebraMap _ (SchofieldPrincipalRing tau A)).mapMatrix
        (rightSchofieldMatrix tau A)).det)
      rw [← RingHom.map_det, rightSchofieldMatrix_det]
      exact IsLocalization.Away.algebraMap_isUnit (schofieldPolyRight tau A))

open Classical in
/-- Value of the universal matrix on its principal open. -/
theorem eval_localSchofieldUnit {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (hs : schofieldDet tau A B ≠ 0) :
    ((localSchofieldUnit tau A).val).map
      (MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (by rwa [eval_schofieldPolyRight])) = (diffMatrix A B).submatrix id tau := by
  calc
    _ = (rightSchofieldMatrix tau A).map (MvPolynomial.eval (arrowCoords b b k B)) :=
      Matrix.ext fun i j ↦ MvPolynomial.principalEval_algebraMap (schofieldPolyRight tau A)
        (arrowCoords b b k B) (by rwa [eval_schofieldPolyRight])
          ((rightSchofieldMatrix tau A) i j)
    _ = _ := eval_rightSchofieldMatrix tau A B

end Quiver.RepSpace.Reduction
