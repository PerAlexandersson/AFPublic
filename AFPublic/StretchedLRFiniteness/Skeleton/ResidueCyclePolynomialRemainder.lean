/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleMovingDetection
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentReduced
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePrimitiveGenericity
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLabelIndependence

/-! # Detection without choosing geometric factor labels -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- The actual two reduced equations in independent source variables over the
rational target field. -/
@[expose] def reducedPairIdeal (t u : Fin D.count) :
    Ideal (MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetFunctionField p.target)) :=
  Ideal.span {rename Sum.inl (atGenericTarget (D.test t).polynomial),
    rename Sum.inr (atGenericTarget (D.test u).polynomial)}

/-- Detection is exactly a nonzero polynomial remainder modulo the two reduced
test equations, before choosing geometric labels. -/
theorem residue_detection_iff_reduced_ideal_remainder
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial) (t u : Fin D.count) :
    (∃ i j, D.polynomialResidueRelation labels t u i j) ↔
      ∃ w : D.ResidueIndex t u, D.rawResiduePolynomial t u w ∉ D.reducedPairIdeal t u := by
  let k := TargetFunctionField p.target
  let K := TargetAlgebraicClosure p.target
  have he (w : D.ResidueIndex t u) :
      D.rawResiduePolynomial t u w ∉ D.reducedPairIdeal t u ↔
      ∃ (x : RepVar (D.dimension t) → K) (y : RepVar (D.dimension u) → K),
        eval x (atGeometricGenericTarget (D.test t).polynomial) = 0 ∧
        eval y (atGeometricGenericTarget (D.test u).polynomial) = 0 ∧
        eval (Sum.elim x y) (map (algebraMap k K) (D.rawResiduePolynomial t u w)) ≠ 0 := by
    have hd := map_mem_pair_iff_of_field (L := K)
      (rename Sum.inl (atGenericTarget (D.test t).polynomial))
      (rename Sum.inr (atGenericTarget (D.test u).polynomial)) (D.rawResiduePolynomial t u w)
    unfold reducedPairIdeal
    rw [← not_iff_not.mpr hd]
    simpa only [map_rename, atGeometricGenericTarget] using
      not_mem_two_equations_iff_point
        (atGeometricGenericTarget (D.test t).polynomial)
        (atGeometricGenericTarget (D.test u).polynomial)
        (labels t).squarefree (labels u).squarefree
        (map (algebraMap k K) (D.rawResiduePolynomial t u w))
  constructor
  · rintro ⟨i, j, hij⟩
    obtain ⟨x, y, w, hx, hy, hw⟩ := D.exists_residue_point labels t u i j hij
    exact ⟨w, (he w).mpr ⟨x, y, hx, hy, hw⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := (he w).mp hw
    exact D.residue_relation_of_point labels t u x y w hx hy hxy

/-- The exact same ideal-membership certificate detects the actual moving map. -/
theorem moving_detection_iff_reduced_ideal_remainder (t u : Fin D.count) :
    (∃ i j, D.NonzeroMovingConnectingMap D.geometricLabels t u i j) ↔
      ∃ w : D.ResidueIndex t u, D.rawResiduePolynomial t u w ∉ D.reducedPairIdeal t u := by
  simp_rw [← D.relation_iff_nonzero_connecting]
  exact D.residue_detection_iff_reduced_ideal_remainder D.geometricLabels t u

end StretchedLRFiniteness.Skeleton.TestDecomposition
