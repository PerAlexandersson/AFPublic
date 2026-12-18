/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatChart
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian

/-! # A nonvanishing diagonal minor at an independent chart point -/

public section

namespace Quiver.RepSpace

open MvPolynomial
open scoped Matrix

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open scoped Classical in
private theorem eval₂Hom_chartDiagonalMinor {F K : Type} [CommRing F] [CommRing K]
    (i : F →+* K) (v : ChartVar a b → K) (e : AIdx a b ↪ VIdx a b) :
    eval₂Hom i v (chartDiagonalMinor F e) =
      ((LinearMap.toMatrix' (matrixDifferential a b K (chartPtEquiv v).A
        (chartPtEquiv v).B)).submatrix id e).det := by
  let f := eval₂Hom i v
  let p := chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) F)
  have hA : (p.map f).A = (chartPtEquiv v).A := by
    funext j l h r s
    exact eval₂Hom_X' i v _
  have hB : (p.map f).B = (chartPtEquiv v).B := by
    funext j l h r s
    exact eval₂Hom_X' i v _
  calc
    f (chartDiagonalMinor F e) =
        (((LinearMap.toMatrix' (matrixDifferential a b _ p.A p.B)).submatrix id e).map f).det :=
      f.map_det _
    _ = _ := by
      rw [← Matrix.submatrix_map, ← matrixDifferential_matrix_map, hA, hB]

/-- Vanishing generic Ext supplies a diagonal minor that stays nonzero when evaluated at
algebraically independent chart parameters. The coefficient map can be any field embedding. -/
theorem exists_chartDiagonalMinor_nonzero {k F K : Type} [Field k] [Infinite k] [CommRing F]
    [Field K] [Algebra k K] (i : F →+* K) (v : ChartVar a b → K)
    (hv : AlgebraicIndependent k v) (hab : genericExt a b k = 0) :
    ∃ e : AIdx a b ↪ VIdx a b, eval₂Hom i v (chartDiagonalMinor F e) ≠ 0 := by
  classical
  obtain ⟨A, B, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq a b k
  let w := chartVarOfPair A B
  let p := chartPtEquiv w
  let M := LinearMap.toMatrix' (matrixDifferential a b k p.A p.B)
  have hp : p = chartPtOfPair A B := chartPtEquiv.apply_symm_apply _
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨x, hx⟩ :=
      (matrixDifferential_surjective_iff_finrank_extSpace_eq_zero A B).mpr (hE.trans hab) y
    refine ⟨x, ?_⟩
    change (LinearMap.toMatrix' (matrixDifferential a b k p.A p.B) *ᵥ x) = y
    rwa [LinearMap.toMatrix'_mulVec, hp]
  obtain ⟨e, he⟩ :=
    (AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero M).mp hs
  have hminor : chartDiagonalMinor k e ≠ 0 := by
    intro h0
    have hval := eval₂Hom_chartDiagonalMinor (RingHom.id k) w e
    change eval₂Hom (RingHom.id k) w (chartDiagonalMinor k e) = (M.submatrix id e).det at hval
    rw [h0, map_zero] at hval
    exact he hval.symm
  refine ⟨e, ?_⟩
  have heval : eval₂Hom i v (chartDiagonalMinor F e) = aeval v (chartDiagonalMinor k e) :=
    (eval₂Hom_chartDiagonalMinor i v e).trans
      (eval₂Hom_chartDiagonalMinor (algebraMap k K) v e).symm
  rw [heval]
  exact fun hz ↦ hminor (hv.eq_zero_of_aeval_eq_zero _ hz)

end Quiver.RepSpace
