/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential
public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
public import AFPublic.Shared.RingTheory.MvPolynomial.FlatLocalization
import Mathlib.Tactic

/-! # The actual full graph chart is flat after inverting a diagonal Hom minor -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix MvPolynomial

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ}

/-- The universal chart is natural under every coefficient-ring map. -/
theorem chartPoly_map {k R : Type*} [CommRing k] [CommRing R] (f : k →+* R)
    (t : RepVar (fun i => a i + b i)) :
    MvPolynomial.map f (chartPoly a b k t) = chartPoly a b R t := by
  have hp : (chartPtEquiv
      (MvPolynomial.X : ChartVar a b → MvPolynomial (ChartVar a b) k)).map
        (MvPolynomial.map f) = chartPtEquiv MvPolynomial.X := by
    apply ChartPt.ext
    · funext i r s
      exact MvPolynomial.map_X f _
    · funext i j h r s
      exact MvPolynomial.map_X f _
    · funext i j h r s
      exact MvPolynomial.map_X f _
    · funext i j h r s
      exact MvPolynomial.map_X f _
  have he := chartBlock_map (MvPolynomial.map f)
    (chartPtEquiv (MvPolynomial.X : ChartVar a b → MvPolynomial (ChartVar a b) k))
    t.1.1 t.1.2.1 t.1.2.2
  rw [hp] at he
  exact congrFun (congrFun he (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
open scoped Classical in
/-- The diagonal Hom matrix commutes with coefficient maps, including its original indexing. -/
theorem matrixDifferential_matrix_map {k R : Type*} [CommRing k] [CommRing R]
    (f : k →+* R) (p : ChartPt a b k) :
    LinearMap.toMatrix' (matrixDifferential a b R (p.map f).A (p.map f).B) =
      (LinearMap.toMatrix' (matrixDifferential a b k p.A p.B)).map f := by
  apply Matrix.ext
  rintro ⟨⟨i, j, h⟩, r, s⟩ c
  simp [LinearMap.toMatrix'_apply, matrixDifferential, ChartPt.map,
    Pi.single_apply, apply_ite]

/-- The localization polynomial is a minor of the diagonal differential; graph
and extension coordinates do not occur in that differential. -/
@[expose] def chartDiagonalMinor (k : Type*) [CommRing k] (e : AIdx a b ↪ VIdx a b) :
    MvPolynomial (ChartVar a b) k := by
  classical
  let p := chartPtEquiv (MvPolynomial.X : ChartVar a b → MvPolynomial (ChartVar a b) k)
  exact ((LinearMap.toMatrix' (matrixDifferential a b _ p.A p.B)).submatrix id e).det

open scoped Classical in
/-- The selected original polynomial minor evaluates to the actual chart Jacobian minor. -/
theorem chartJacobianMinor_map {k L : Type*} [CommRing k] [CommRing L]
    (f : MvPolynomial (ChartVar a b) k →+* L)
    (s : RepVar (fun i => a i + b i) ↪ ChartVar a b) :
    f (polynomialJacobianMinor (chartPoly a b k) s) =
      ((TauCeti.jacobiMatrixAt (chartPoly a b L) (fun i => f (X i))).submatrix id s).det := by
  classical
  let g : k →+* L := f.comp C
  have heval (q : MvPolynomial (ChartVar a b) k) :
      eval (fun i => f (X i)) (MvPolynomial.map g q) = f q := by
    have he : (eval (fun i => f (X i))).comp (MvPolynomial.map g) = f := by
      apply ringHom_ext
      · intro c
        simp [g]
      · intro i
        simp
    exact DFunLike.congr_fun he q
  have hm : (Matrix.of fun i j => pderiv (s i) (chartPoly a b k j)).map f =
      ((TauCeti.jacobiMatrixAt (chartPoly a b L) (fun i => f (X i))).submatrix id s).transpose := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, TauCeti.jacobiMatrixAt_apply, id_eq]
    rw [← chartPoly_map g, pderiv_map, heval]
  change f (Matrix.of fun i j => pderiv (s i) (chartPoly a b k j)).det = _
  have hd : f (Matrix.of fun i j => pderiv (s i) (chartPoly a b k j)).det =
      ((Matrix.of fun i j => pderiv (s i) (chartPoly a b k j)).map f).det :=
    f.map_det _
  rw [hd, hm, Matrix.det_transpose]

/-- The genuine full chart coordinate map is flat on the single diagonal-minor open. -/
theorem chartMap_flat_at_diagonalMinor (k : Type*) [CommRing k]
    (e : AIdx a b ↪ VIdx a b) {L : Type*} [CommRing L]
    [Algebra (MvPolynomial (ChartVar a b) k) L]
    [IsLocalization.Away (chartDiagonalMinor k e) L] :
    ((algebraMap (MvPolynomial (ChartVar a b) k) L).comp
      (eval₂Hom C (chartPoly a b k))).Flat := by
  classical
  let S := MvPolynomial (ChartVar a b) k
  let f := algebraMap S L
  let p₀ := chartPtEquiv (MvPolynomial.X : ChartVar a b → S)
  let p := p₀.map f
  have hp : chartPtEquiv.symm p = fun i => f (X i) := by
    funext i
    rcases i with i | (i | (i | i)) <;> rfl
  have hD : IsUnit ((LinearMap.toMatrix' (matrixDifferential a b L p.A p.B)).submatrix id e) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [matrixDifferential_matrix_map]
    have he : ((LinearMap.toMatrix' (matrixDifferential a b S p₀.A p₀.B)).map f
        |>.submatrix id e).det = f (chartDiagonalMinor k e) :=
      (f.map_det _).symm
    rw [he]
    exact IsLocalization.map_units L (⟨chartDiagonalMinor k e, 1, by simp⟩ :
      Submonoid.powers (chartDiagonalMinor k e))
  obtain ⟨s, hs⟩ := selected_chartJacobian_isUnit p e hD
  apply polynomialMap_flat_of_localized_minor (chartPoly a b k) s (chartDiagonalMinor k e)
  rw [chartJacobianMinor_map]
  simpa only [hp] using hs

/-- In particular, one may invert every nonzero diagonal polynomial. Only membership
of the actual chosen Hom minor in the denominator set is required. -/
theorem chartMap_flat_of_isLocalization (k : Type*) [CommRing k]
    (e : AIdx a b ↪ VIdx a b) {L : Type*} [CommRing L]
    (N : Submonoid (MvPolynomial (ChartVar a b) k))
    [Algebra (MvPolynomial (ChartVar a b) k) L] [IsLocalization N L]
    (he : chartDiagonalMinor k e ∈ N) :
    ((algebraMap (MvPolynomial (ChartVar a b) k) L).comp
      (eval₂Hom C (chartPoly a b k))).Flat := by
  apply RingHom.Flat.of_localizationAway _ (chartDiagonalMinor k e) N he
  exact chartMap_flat_at_diagonalMinor k e

end Quiver.RepSpace
