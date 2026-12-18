/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupAssignment
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleJointSplit
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Geometric assigned-label divisibility in the actual split ring -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- The frozen source-coordinate formula commutes with coefficient substitution. -/
theorem map_splitSourceCoordinate {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (a : RepVar p.source) :
    map f (D.splitSourceCoordinate (K := K) a) = D.splitSourceCoordinate (K := L) a := by
  classical
  simp [splitSourceCoordinate, apply_ite]

/-- Restricting the actual full source commutes with extension of coefficient fields. -/
theorem map_splitSourceSubstitution {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (P : MvPolynomial (RepVar p.source) K) :
    map f (D.splitSourceSubstitution P) = D.splitSourceSubstitution (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [splitSourceSubstitution]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, map_X]
    rw [hP]
    congr 1
    simp only [splitSourceSubstitution, aeval_X, D.map_splitSourceCoordinate]

set_option backward.isDefEq.respectTransparency false in
/-- Localizing the common target commutes with the literal split-source restriction. -/
theorem genericRight_jointSplit
    (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
    genericRight (D.jointSplit P) =
      D.splitSourceSubstitution (genericRight P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [jointSplit, genericRight, splitSourceSubstitution]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, hP]
    congr 1
    cases a with
    | inl a =>
      change genericRight (D.jointSplit (X (Sum.inl a))) =
        aeval (D.splitSourceCoordinate (K := TargetFunctionField p.target))
          (genericRight (X (Sum.inl a)))
      rw [jointSplit, eval₂Hom_X', Sum.elim_inl, genericRight_rename_inl]
      have hX : genericRight
          (X (Sum.inl a) : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) = X a := by
        rw [← rename_X (R := ℂ) Sum.inl a, genericRight_rename_inl, map_X]
      rw [hX, aeval_X]
      exact D.map_splitSourceCoordinate (algebraMap ℂ (TargetFunctionField p.target)) a
    | inr b => simp [jointSplit, genericRight, splitSourceSubstitution]

set_option backward.isDefEq.respectTransparency false in
/-- The joint-ring restriction identifies with the previously frozen geometric pullback. -/
theorem geometric_jointSplit
    (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
    map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
      (genericRight (D.jointSplit P)) =
        D.splitSourceSubstitution (atGeometricGenericTarget P) := by
  rw [D.genericRight_jointSplit, D.map_splitSourceSubstitution,
    genericRight_eq_atGenericTarget]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every named geometric test label divides the actual restriction of its assigned
original group polynomial. No geometric residue detection is used in this theorem. -/
theorem assigned_label_dvd_splitGroupPolynomial (hp : p.IsReduced)
    (labels : ∀ j, GeometricFactorLabels (D.test j).polynomial)
    (j : Fin D.count) (ℓ : Fin (labels j).count) :
    rename (D.sourceTestEmbedding j) ((labels j).factor ℓ) ∣
      D.splitGroupPolynomial (D.group j) := by
  have hd := map_dvd
    (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)))
      (D.rational_test_dvd_assigned_group hp j)
  rw [D.geometric_jointSplit] at hd
  have hl : (labels j).factor ℓ ∣ atGeometricGenericTarget (D.test j).polynomial :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ ℓ)).trans (labels j).complete.symm.dvd
  have hr := map_dvd (rename (R := TargetAlgebraicClosure p.target) (D.sourceTestEmbedding j)) hl
  apply hr.trans
  simpa only [map_rename, atGeometricGenericTarget, splitGroupPolynomial] using hd

end StretchedLRFiniteness.Skeleton.TestDecomposition
