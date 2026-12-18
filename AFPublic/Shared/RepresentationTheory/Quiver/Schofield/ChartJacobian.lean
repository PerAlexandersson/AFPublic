/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericDiagonalChart
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartOutput
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartOutputBlocks
import AFPublic.Shared.LinearAlgebra.Matrix.TransformedBlock
import Mathlib.Tactic

/-!
# Jacobian of the marked-solution projection

In the balanced case the graph chart has square Jacobian. We compare
its determinant with the Schofield determinant in the full coordinate
ring, including the graph and extension variables.
-/

public section

namespace Quiver.RepSpace

open Matrix MvPolynomial

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {R : Type} [CommRing R]

/-- Pull back the universal Schofield determinant along the two diagonal blocks. -/
theorem chartDiagonalMinor_eq_rename (τ : AIdx a b ≃ VIdx a b) :
    chartDiagonalMinor R τ.toEmbedding =
      rename (fun i ↦ chartVariableEquiv.symm (.inr i) : ChartDiagonalVar a b → ChartVar a b)
        (MvPolynomial.map (Int.castRingHom R) (schofieldDetPoly a b τ)) := by
  classical
  let f : MvPolynomial (ChartDiagonalVar a b) ℤ →+* MvPolynomial (ChartVar a b) R :=
    (rename (R := R) (fun i ↦ chartVariableEquiv.symm (.inr i))).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom R))
  let p := chartDiagonalPoint (a := a) (b := b) ℤ
  have hA : (chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) R)).A =
      (p.map f).A := by
    funext i j h r s
    change X (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩)) = f (X (.inl ⟨⟨i, j, h⟩, r, s⟩))
    simp [f, chartVariableEquiv]
  have hB : (chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) R)).B =
      (p.map f).B := by
    funext i j h r s
    change X (.inr (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩))) = f (X (.inr ⟨⟨i, j, h⟩, r, s⟩))
    simp [f, chartVariableEquiv]
  unfold chartDiagonalMinor
  dsimp only
  rw [hA, hB, matrixDifferential_matrix_map]
  exact (f.map_det ((diffMatrixPoly a b).submatrix id τ)).symm

open scoped Classical in
/-- Over every commutative ring the balanced differential has determinant
associated to the determinant of its Hom block. -/
theorem chartJacobian_associated_at (τ : AIdx a b ≃ VIdx a b)
    (e : RepVar (fun i ↦ a i + b i) ≃ ChartVar a b) (x : ChartVar a b → R) :
    let p := chartPtEquiv x
    Associated ((TauCeti.jacobiMatrixAt (chartPoly a b R) x).submatrix id e).det
      ((LinearMap.toMatrix' (matrixDifferential a b R p.A p.B)).submatrix id τ).det := by
  classical
  intro p
  apply associated_det_of_transformed_blocks _ _ e τ (chartOutputEquiv p)
  · intro w i
    rw [jacobiMatrixAt_chartPoly_mulVec_ring, LinearMap.toMatrix'_mulVec]
    exact chartConjugateOutput_lower p w i
  · intro v j
    rw [jacobiMatrixAt_chartPoly_mulVec_ring]
    rcases j with j | (j | j) <;> rcases j with ⟨⟨i, l, h⟩, r, s⟩
    · exact congrArg (fun M ↦ M (.inl r) (.inl s)) (chartConjugateOutput_free p v i l h)
    · exact congrArg (fun M ↦ M (.inr r) (.inr s)) (chartConjugateOutput_free p v i l h)
    · exact congrArg (fun M ↦ M (.inl r) (.inr s)) (chartConjugateOutput_free p v i l h)

open scoped Classical in
/-- The balanced polynomial Jacobian is the Schofield determinant up to a unit. -/
theorem chartJacobian_associated (τ : AIdx a b ≃ VIdx a b)
    (e : RepVar (fun i ↦ a i + b i) ≃ ChartVar a b) :
    Associated (polynomialJacobianMinor (chartPoly a b R) e)
      (chartDiagonalMinor R τ.toEmbedding) := by
  classical
  have he := chartJacobianMinor_map (a := a) (b := b)
    (RingHom.id (MvPolynomial (ChartVar a b) R)) e.toEmbedding
  rw [RingHom.id_apply] at he
  exact he.symm ▸ chartJacobian_associated_at τ e (X : _ → MvPolynomial (ChartVar a b) R)

open scoped Classical in
/-- Irreducibility of the joint determinant gives a reduced irreducible
critical divisor, with no extra components in the graph variables. -/
theorem irreducible_chartJacobian [IsDomain R] (τ : AIdx a b ≃ VIdx a b)
    (e : RepVar (fun i ↦ a i + b i) ≃ ChartVar a b)
    (h : Irreducible (MvPolynomial.map (Int.castRingHom R) (schofieldDetPoly a b τ))) :
    Irreducible (polynomialJacobianMinor (chartPoly a b R) e) := by
  apply (chartJacobian_associated τ e).symm.irreducible
  rw [chartDiagonalMinor_eq_rename]
  exact irreducible_rename_of_injective _ (chartVariableEquiv.symm.injective.comp
    Sum.inr_injective) h

end Quiver.RepSpace
