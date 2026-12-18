/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarHomComplex
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ConstantMatrixExactness
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SchofieldPolynomialMatrix
import Mathlib.Tactic

/-!
# The universal scalar Hom cokernel is the actual Schofield cokernel

## Main declarations

* `cokernelCongr`
* `scalarCoordinateDifferential_equiv`
* `scalarCoordinateCokernelEquiv`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

/-- Isomorphic source and target coordinates of a differential identify its cokernel. -/
def cokernelCongr {R X Y X' Y' : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
    (f : X →ₗ[R] Y) (g : X' →ₗ[R] Y') (eX : X ≃ₗ[R] X') (eY : Y ≃ₗ[R] Y')
    (h : eY.toLinearMap.comp f = g.comp eX.toLinearMap) :
    (Y ⧸ LinearMap.range f) ≃ₗ[R] (Y' ⧸ LinearMap.range g) :=
  Submodule.Quotient.equiv _ _ eY (by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨eX x, (LinearMap.congr_fun h x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨f (eX.symm x), ⟨eX.symm x, rfl⟩, ?_⟩
      have hh : eY (f (eX.symm x)) = g (eX (eX.symm x)) :=
        LinearMap.congr_fun h (eX.symm x)
      rw [eX.apply_symm_apply] at hh
      exact hh)

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R] (a b : Q → ℕ)

/-- Standard vertex coordinates of the scalar-extended coordinate target. -/
def scalarCoordinateC0Equiv :
    ScalarHomC0 (k := k) (R := R) a (fun i ↦ Fin (b i) → k) ≃ₗ[R] (VIdx a b → R) where
  toFun f x := constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1)) (f x.1 x.2.2) x.2.1
  invFun f i c := (constantExtensionCoordinates (k := k) (R := R) (Fin (b i))).symm
    (fun r ↦ f ⟨i, r, c⟩)
  left_inv f := by
    funext i c
    exact (constantExtensionCoordinates (k := k) (R := R) (Fin (b i))).symm_apply_apply (f i c)
  right_inv f := by
    funext x
    exact congrFun ((constantExtensionCoordinates (k := k) (R := R)
      (Fin (b x.1))).apply_symm_apply (fun r ↦ f ⟨x.1, r, x.2.2⟩)) x.2.1
  map_add' f g := by
    funext x
    exact congrFun (map_add (constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1))) _ _)
      x.2.1
  map_smul' t f := by
    funext x
    exact congrFun (map_smul (constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1))) t _)
      x.2.1

/-- Standard arrow coordinates of the scalar-extended coordinate target. -/
def scalarCoordinateC1Equiv :
    ScalarHomC1 (k := k) (R := R) a (fun i ↦ Fin (b i) → k) ≃ₗ[R] (AIdx a b → R) where
  toFun f x := constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1.2.1))
    (f x.1.1 x.1.2.1 x.1.2.2 x.2.2) x.2.1
  invFun f i j e c := (constantExtensionCoordinates (k := k) (R := R) (Fin (b j))).symm
    (fun r ↦ f ⟨⟨i, j, e⟩, r, c⟩)
  left_inv f := by
    funext i j e c
    exact (constantExtensionCoordinates (k := k) (R := R) (Fin (b j))).symm_apply_apply (f i j e c)
  right_inv f := by
    funext x
    exact congrFun ((constantExtensionCoordinates (k := k) (R := R)
      (Fin (b x.1.2.1))).apply_symm_apply (fun r ↦ f ⟨x.1, r, x.2.2⟩)) x.2.1
  map_add' f g := by
    funext x
    exact congrFun (map_add (constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1.2.1))) _ _)
      x.2.1
  map_smul' t f := by
    funext x
    exact congrFun (map_smul (constantExtensionCoordinates (k := k) (R := R) (Fin (b x.1.2.1))) t _)
      x.2.1

/-- In standard coordinates a scalar-extended arrow is its coefficientwise constant matrix. -/
theorem scalarCoordinate_arrow (B : CoordRep k Q b) (i j : Q) (e : i ⟶ j)
    (x : R ⊗[k] (Fin (b i) → k)) :
    constantExtensionCoordinates (k := k) (R := R) (Fin (b j)) ((B i j e).baseChange R x) =
      ((LinearMap.toMatrix' (B i j e)).map (algebraMap k R)).mulVec
        (constantExtensionCoordinates (k := k) (R := R) (Fin (b i)) x) := by
  have h := constantExtensionCoordinates_comm (R := R) (LinearMap.toMatrix' (B i j e))
  have he : (LinearMap.toMatrix' (B i j e)).mulVecLin = B i j e :=
    Matrix.toLin'_toMatrix' _
  rw [he] at h
  exact (LinearMap.congr_fun h x).symm

/-- The actual scalar Hom differential is AF's coordinate matrix differential. -/
theorem scalarCoordinateDifferential_equiv
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (B : CoordRep k Q b)
    (f : ScalarHomC0 (k := k) (R := R) a (fun i ↦ Fin (b i) → k)) :
    scalarCoordinateC1Equiv a b (scalarHomDifferential A B f) =
      matrixDifferential a b R A (fun i j e ↦ (LinearMap.toMatrix' (B i j e)).map (algebraMap k R))
        (scalarCoordinateC0Equiv a b f) := by
  funext x
  rcases x with ⟨⟨i, j, e⟩, r, c⟩
  change constantExtensionCoordinates (k := k) (R := R) (Fin (b j))
    ((B i j e).baseChange R (f i c) - ∑ t, A i j e t c • f j t) r = _
  rw [map_sub, map_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [scalarCoordinate_arrow]
  change (∑ t : Fin (b i), algebraMap k R (LinearMap.toMatrix' (B i j e) r t) *
      constantExtensionCoordinates (k := k) (R := R) (Fin (b i)) (f i c) t) -
    (∑ t : Fin (a j), A i j e t c *
      constantExtensionCoordinates (k := k) (R := R) (Fin (b j)) (f j t) r) =
    (∑ t : Fin (b i), algebraMap k R (LinearMap.toMatrix' (B i j e) r t) *
      constantExtensionCoordinates (k := k) (R := R) (Fin (b i)) (f i c) t) -
    (∑ t : Fin (a j),
      constantExtensionCoordinates (k := k) (R := R) (Fin (b j)) (f j t) r * A i j e t c)
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The concrete universal scalar Hom cokernel is exactly the Schofield matrix cokernel. -/
def scalarCoordinateCokernelEquiv (B : CoordRep k Q b) (τ : AIdx a b ≃ VIdx a b) :
    (ScalarHomC1 (k := k) (R := MvPolynomial (RepVar a) k) a (fun i ↦ Fin (b i) → k) ⧸
      LinearMap.range (scalarHomDifferential (R := MvPolynomial (RepVar a) k)
        (fun i j e r c ↦ MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar a)) B))
      ≃ₗ[MvPolynomial (RepVar a) k] matrixCokernel (schofieldLeftMatrix a b τ B) := by
  classical
  let A (i j : Q) (e : i ⟶ j) :
      Matrix (Fin (a j)) (Fin (a i)) (MvPolynomial (RepVar a) k) :=
    fun r c ↦ MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar a)
  let D := matrixDifferential a b (MvPolynomial (RepVar a) k) A
    (fun i j e ↦ (LinearMap.toMatrix' (B i j e)).map (algebraMap k _))
  apply cokernelCongr (scalarHomDifferential A B) (schofieldLeftMatrix a b τ B).mulVecLin
    ((scalarCoordinateC0Equiv a b).trans (LinearEquiv.funCongrLeft _ _ τ))
    (scalarCoordinateC1Equiv a b)
  refine LinearMap.ext fun f ↦ ?_
  funext x
  have hd := scalarCoordinateDifferential_equiv a b A B f
  have hN : schofieldLeftMatrix a b τ B = (LinearMap.toMatrix' D).submatrix id τ :=
    schofieldLeftMatrix_eq_differential a b τ B
  rw [hN]
  have hm := Matrix.submatrix_mulVec_equiv (LinearMap.toMatrix' D)
    (fun y ↦ scalarCoordinateC0Equiv a b f (τ y)) id τ
  have hc : ((fun y ↦ scalarCoordinateC0Equiv a b f (τ y)) ∘ τ.symm) =
      scalarCoordinateC0Equiv a b f := by
    funext y
    exact congrArg (scalarCoordinateC0Equiv a b f) (τ.apply_symm_apply y)
  rw [hc, LinearMap.toMatrix'_mulVec] at hm
  exact congrFun (hd.trans hm.symm) x

end Quiver.RepSpace.Spanning
