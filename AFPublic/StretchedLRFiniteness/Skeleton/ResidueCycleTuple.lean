/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleProducts
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAlgebra
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePaths
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Complete tuples for the actual polynomial residue cycle -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Full test matrices evaluated at one source and the fixed geometric generic target. -/
def specializedResidueMatrix (t : Fin D.count)
    (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target) :
    Matrix (AIdx (D.dimension t) p.target) (AIdx (D.dimension t) p.target)
      (TargetAlgebraicClosure p.target) :=
  (D.residueTestMatrix t).map
    (MvPolynomial.eval₂Hom (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)) x)

/-- One target representation, fixed before choosing any test source or residue. -/
def geometricGenericTarget :
    CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex p.target :=
  (arrowCoords p.target p.target _).symm
    (fun a ↦ algebraMap (MvPolynomial (RepVar p.target) ℂ)
      (TargetAlgebraicClosure p.target) (MvPolynomial.X a))

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The specialized matrix is the actual full differential at the chosen source
and the single fixed geometric generic target. -/
theorem specializedResidueMatrix_eq_diffMatrix (t : Fin D.count)
    (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target) :
    D.specializedResidueMatrix t x =
      (diffMatrix ((arrowCoords (D.dimension t) (D.dimension t) _).symm x)
        (geometricGenericTarget (p := p))).submatrix id (D.test t).indexing := by
  rw [diffMatrix_eq_aeval]
  let ev : MvPolynomial (RepVar (D.dimension t) ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (RepVar (D.dimension t)) (TargetFunctionField p.target) :=
    MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (Sum.elim MvPolynomial.X (fun a ↦ MvPolynomial.C
        (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ (MvPolynomial.X a))))
  have he : (MvPolynomial.eval₂Hom (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)) x).comp
        (ev.comp (MvPolynomial.map (Int.castRingHom ℂ))) =
      (MvPolynomial.eval₂Hom (Int.castRingHom (TargetAlgebraicClosure p.target)) (coords
        ((arrowCoords (D.dimension t) (D.dimension t) _).symm x)
        (geometricGenericTarget (p := p)))) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [ev]
    · intro a
      cases a with
      | inl a => simp [ev, coords]
      | inr a =>
        simp only [RingHom.comp_apply, MvPolynomial.map_X, ev,
          MvPolynomial.eval₂Hom_X', Sum.elim_inr, MvPolynomial.eval₂Hom_C, coords,
          geometricGenericTarget,
          LinearEquiv.apply_symm_apply]
        exact (IsScalarTower.algebraMap_apply (MvPolynomial (RepVar p.target) ℂ)
          (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)
          (MvPolynomial.X a)).symm
  apply Matrix.ext
  intro a c
  simpa only [specializedResidueMatrix, residueTestMatrix, atGenericTarget,
    Matrix.map_apply, Matrix.submatrix_apply, id_eq, ev, RingHom.comp_apply,
    MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom, algebraMap_int_eq] using RingHom.congr_fun he
      (diffMatrixPoly (D.dimension t) p.target a ((D.test t).indexing c))

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Specialization commutes with the full determinant. -/
theorem det_specializedResidueMatrix (t : Fin D.count)
    (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target) :
    (D.specializedResidueMatrix t x).det = MvPolynomial.aeval x
      (atGeometricGenericTarget (determinantPolynomial (D.test t).indexing)) := by
  rw [specializedResidueMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    D.det_residueTestMatrix]
  simp only [atGeometricGenericTarget, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp,
    MvPolynomial.coe_eval₂Hom]

set_option backward.isDefEq.respectTransparency false in
/-- The full generic test determinant is nonzero, including its nonzero source gcd. -/
theorem geometric_full_test_ne_zero (t : Fin D.count) :
    atGeometricGenericTarget (determinantPolynomial (D.test t).indexing) ≠ 0 := by
  have hg : atGeometricGenericTarget
      (MvPolynomial.rename Sum.inl (D.test t).gcd) =
      MvPolynomial.map (algebraMap ℂ (TargetAlgebraicClosure p.target)) (D.test t).gcd := by
    rw [atGeometricGenericTarget_eq_eval₂, MvPolynomial.eval₂Hom_rename]
    change MvPolynomial.eval₂Hom (MvPolynomial.C.comp
      (algebraMap ℂ (TargetAlgebraicClosure p.target))) MvPolynomial.X _ = _
    rw [← MvPolynomial.map_eq_eval₂Hom_C_comp]
  rw [(D.test t).factorization]
  simp only [atGeometricGenericTarget, atGenericTarget, map_mul] at hg ⊢
  apply mul_ne_zero
  · rw [hg]
    exact fun hz ↦ (D.test t).isGcd.1
      (MvPolynomial.map_injective _ (algebraMap ℂ
        (TargetAlgebraicClosure p.target)).injective (hz.trans (map_zero _).symm))
  · exact fun hz ↦ (D.generic_irreducible t).ne_zero
      (MvPolynomial.map_injective _ (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target)).injective (hz.trans (map_zero _).symm))

open scoped Classical in
/-- An arbitrary original test admits a nonsingular point at this same fixed target. -/
theorem exists_nonsingular_residue_test (t : Fin D.count) :
    ∃ x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target,
      (D.specializedResidueMatrix t x).det ≠ 0 := by
  let F := atGeometricGenericTarget (determinantPolynomial (D.test t).indexing)
  obtain ⟨x, _, hx⟩ := MvPolynomial.exists_simultaneous_nonvanishing_mod_prime
    (⊥ : Ideal (MvPolynomial (RepVar (D.dimension t))
      (TargetAlgebraicClosure p.target))) (fun _ : Unit ↦ F)
    (fun _ ↦ by simpa only [Ideal.mem_bot] using D.geometric_full_test_ne_zero t)
  exact ⟨x, (D.det_specializedResidueMatrix t x).symm ▸ hx ()⟩

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Residue specialization uses the standard actual arrow cochain, with no rational lift. -/
theorem eval_rawResiduePolynomial (t u : Fin D.count)
    (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target)
    (y : RepVar (D.dimension u) → TargetAlgebraicClosure p.target)
    (w : D.ResidueIndex t u) :
    MvPolynomial.aeval (Sum.elim x y)
      (MvPolynomial.map (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target)) (D.rawResiduePolynomial t u w)) =
      ((D.specializedResidueMatrix t x).adjugate *
        (extensionMatrix ((arrowCoords (D.dimension t) (D.dimension u)
          (TargetAlgebraicClosure p.target)).symm (Pi.single w.1 1))).submatrix
            id (D.test u).indexing *
        (D.specializedResidueMatrix u y).adjugate) w.2.1 w.2.2 := by
  have h := D.map_rawResiduePolynomial t u
    (MvPolynomial.eval₂Hom (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)) (Sum.elim x y)) w
  simpa only [specializedResidueMatrix, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr] using h

end TestDecomposition

end StretchedLRFiniteness.Skeleton
