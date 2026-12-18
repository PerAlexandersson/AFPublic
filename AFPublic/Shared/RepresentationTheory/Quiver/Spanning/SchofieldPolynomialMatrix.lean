/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.CokernelDeterminantComparison
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-!
# Polynomial Hom cokernels and exact Schofield determinants

## Main declarations

* `schofieldLeftMatrix`
* `schofieldLeftMatrix_eq_differential`
* `det_schofieldLeftMatrix`
* `pathDeterminant_eq_schofield_of_cokernel_equiv`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

/-- The presented module of a rectangular matrix. -/
abbrev matrixCokernel {R m n : Type*} [CommRing R] [Fintype n] (M : Matrix m n R) :=
  (m → R) ⧸ LinearMap.range M.mulVecLin

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] (a b : Q → ℕ)

/-- The actual square universal Hom differential, after specializing the kernel representation.
It is the matrix whose determinant is AF's Schofield polynomial, with the AF column ordering. -/
def schofieldLeftMatrix (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) :
    Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar a) k) :=
  ((diffMatrixPoly a b).map
    (eval₂Hom (Int.castRingHom _) (Sum.elim MvPolynomial.X
      (fun j ↦ MvPolynomial.C (arrowCoords b b k B j))))).submatrix id τ

open Classical in
omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Coefficient change commutes with the matrix of the universal Hom differential. -/
theorem map_matrixDifferential_matrix {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (B : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) R) :
    (LinearMap.toMatrix' (matrixDifferential a b R A B)).map φ =
      LinearMap.toMatrix' (matrixDifferential a b T
        (fun i j e ↦ (A i j e).map φ) (fun i j e ↦ (B i j e).map φ)) := by
  ext r t
  simp [LinearMap.toMatrix'_apply, matrixDifferential, Matrix.map_apply, Pi.single_apply, apply_ite]

open Classical in
omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The concrete matrix is exactly the universal polynomial Hom differential with constant
kernel-arrow coefficients; it retains AF's minus sign and column permutation tau. -/
theorem schofieldLeftMatrix_eq_differential
    (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) :
    schofieldLeftMatrix a b τ B =
      (LinearMap.toMatrix' (matrixDifferential a b (MvPolynomial (RepVar a) k)
        (fun i j e r t ↦ MvPolynomial.X (⟨⟨i, j, e⟩, r, t⟩ : RepVar a))
        (fun i j e r t ↦ MvPolynomial.C (LinearMap.toMatrix' (B i j e) r t)))).submatrix
          id τ := by
  let F : MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* MvPolynomial (RepVar a) k :=
    eval₂Hom (Int.castRingHom _) (Sum.elim MvPolynomial.X
      (fun j ↦ MvPolynomial.C (arrowCoords b b k B j)))
  let A₀ (i j : Q) (e : i ⟶ j) :
      Matrix (Fin (a j)) (Fin (a i)) (MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :=
    fun r t ↦ X (Sum.inl (⟨⟨i, j, e⟩, r, t⟩ : RepVar a))
  let B₀ (i j : Q) (e : i ⟶ j) :
      Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :=
    fun r t ↦ X (Sum.inr (⟨⟨i, j, e⟩, r, t⟩ : RepVar b))
  have h := map_matrixDifferential_matrix a b F A₀ B₀
  have hA : (fun i j e ↦ (A₀ i j e).map F) =
      (fun i j e r t ↦ X (⟨⟨i, j, e⟩, r, t⟩ : RepVar a)) := by
    funext i j e r t
    change F (X (Sum.inl (⟨⟨i, j, e⟩, r, t⟩ : RepVar a))) = _
    simp [F]
  have hB : (fun i j e ↦ (B₀ i j e).map F) =
      (fun i j e r t ↦ C (LinearMap.toMatrix' (B i j e) r t)) := by
    funext i j e r t
    change F (X (Sum.inr (⟨⟨i, j, e⟩, r, t⟩ : RepVar b))) = _
    simp [F, arrowCoords]
  rw [hA, hB] at h
  exact congrArg (fun M ↦ M.submatrix id τ) h

open Classical in
/-- This is an exact polynomial equality, with no unspecified scalar. -/
theorem det_schofieldLeftMatrix (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) :
    Matrix.det (schofieldLeftMatrix a b τ B) = schofieldPolyLeft τ B := by
  let F : MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* MvPolynomial (RepVar a) k :=
    eval₂Hom (Int.castRingHom _) (Sum.elim MvPolynomial.X
      (fun j ↦ MvPolynomial.C (arrowCoords b b k B j)))
  change Matrix.det (((diffMatrixPoly a b).submatrix id τ).map F) =
    F (Matrix.det ((diffMatrixPoly a b).submatrix id τ))
  exact (F.map_det _).symm

/-- Concrete A7 determinant reduction: an isomorphism of the two polynomial cokernels
implies equality of the path and Schofield determinants up to a constant field unit.
Zeroth Fitting ideals preserve the full determinant, including every multiplicity. -/
theorem pathDeterminant_eq_schofield_of_cokernel_equiv {S I J : Type*}
    [Fintype S] [DecidableEq S] (D : PathStrandData a S I J) (c : S → k)
    (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b)
    (e : matrixCokernel (specializedPathMatrix a D c).transpose ≃ₗ[MvPolynomial (RepVar a) k]
      matrixCokernel (schofieldLeftMatrix a b τ B)) :
    ∃ u : kˣ, Matrix.det (specializedPathMatrix a D c) =
      (u : k) • schofieldPolyLeft τ B := by
  classical
  obtain ⟨u, hu⟩ := det_eq_const_unit_mul_of_coker_equiv
    (specializedPathMatrix a D c).transpose (schofieldLeftMatrix a b τ B) e
  refine ⟨u, ?_⟩
  rw [Matrix.det_transpose, det_schofieldLeftMatrix] at hu
  simpa only [MvPolynomial.smul_eq_C_mul] using hu

end Quiver.RepSpace.Spanning
