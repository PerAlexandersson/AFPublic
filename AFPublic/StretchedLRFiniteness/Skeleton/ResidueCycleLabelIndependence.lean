/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGenericPoints
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleRelations
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Detection is independent of geometric factor representatives

## Main declarations

* `TestDecomposition.exists_residue_point`: a polynomial relation has an actual point
  on the two reduced equations where the same raw residue is nonzero.
* `TestDecomposition.polynomialResidueDetection_independent_labels`: changing complete
  geometric labels does not change existence of a moving raw residue.

Source: companion `local-extension-blocks-and-residues`, spreading a moving component to
geometric labels. Primeness and the Nullstellensatz perform this step algebraically.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

namespace GeometricFactorLabels

/-- A zero of the reduced equation lies on at least one of its complete factor labels. -/
theorem exists_factor_zero {σ τ : Type} {P : MvPolynomial (σ ⊕ τ) ℂ}
    (labels : GeometricFactorLabels P)
    (x : σ → AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)))
    (hx : eval x (atGeometricGenericTarget P) = 0) :
    ∃ i, eval x (labels.factor i) = 0 := by
  classical
  by_contra! hn
  have hp : (∏ i, eval x (labels.factor i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i
  have ha := labels.complete.map (eval x)
  rw [map_prod] at ha
  exact (ha.ne_zero_iff.mpr hp) hx

end GeometricFactorLabels

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- A moving label-pair relation supplies a point on both reduced test equations
where an actual raw standard-cochain residue survives. -/
theorem exists_residue_point
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count) (i : Fin (labels t).count) (j : Fin (labels u).count)
    (hrel : D.polynomialResidueRelation labels t u i j) :
    ∃ (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target)
      (y : RepVar (D.dimension u) → TargetAlgebraicClosure p.target)
      (w : D.ResidueIndex t u),
      eval x (atGeometricGenericTarget (D.test t).polynomial) = 0 ∧
      eval y (atGeometricGenericTarget (D.test u).polynomial) = 0 ∧
      eval (Sum.elim x y) (map (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target)) (D.rawResiduePolynomial t u w)) ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := hrel
  let I := D.pairComponentIdeal labels t u i j
  let F : Fin 1 → MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetAlgebraicClosure p.target) := fun _ ↦
    map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
      (D.rawResiduePolynomial t u w)
  obtain ⟨z, hz, hF⟩ := exists_simultaneous_nonvanishing_mod_prime I F (fun _ ↦ hw)
  let x := fun a ↦ z (Sum.inl a)
  let y := fun a ↦ z (Sum.inr a)
  have hx : eval x ((labels t).factor i) = 0 := by
    have he := hz (rename Sum.inl ((labels t).factor i))
      (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    rw [aeval_rename] at he
    exact he
  have hy : eval y ((labels u).factor j) = 0 := by
    have he := hz (rename Sum.inr ((labels u).factor j))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    rw [aeval_rename] at he
    exact he
  have hp (s : Fin D.count) (a : Fin (labels s).count)
      (v : RepVar (D.dimension s) → TargetAlgebraicClosure p.target)
      (hv : eval v ((labels s).factor a) = 0) :
      eval v (atGeometricGenericTarget (D.test s).polynomial) = 0 := by
    obtain ⟨q, hq⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).trans
      (labels s).complete.symm.dvd
    rw [hq, map_mul, hv, zero_mul]
  refine ⟨x, y, w, hp t i x hx, hp u j y hy, ?_⟩
  have he : Sum.elim x y = z := by funext a; cases a <;> rfl
  rw [he]
  exact hF 0

/-- A point on the two reduced equations with a surviving raw residue gives a relation
for any choice of complete geometric labels. -/
theorem residue_relation_of_point
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count)
    (x : RepVar (D.dimension t) → TargetAlgebraicClosure p.target)
    (y : RepVar (D.dimension u) → TargetAlgebraicClosure p.target)
    (w : D.ResidueIndex t u)
    (hx : eval x (atGeometricGenericTarget (D.test t).polynomial) = 0)
    (hy : eval y (atGeometricGenericTarget (D.test u).polynomial) = 0)
    (hw : eval (Sum.elim x y) (map (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)) (D.rawResiduePolynomial t u w)) ≠ 0) :
    ∃ i j, D.polynomialResidueRelation labels t u i j := by
  obtain ⟨i, hi⟩ := (labels t).exists_factor_zero x hx
  obtain ⟨j, hj⟩ := (labels u).exists_factor_zero y hy
  refine ⟨i, j, w, ?_⟩
  have hI : ResiduePolynomial.pairIdeal ((labels t).factor i) ((labels u).factor j) ≤
      RingHom.ker (eval (Sum.elim x y)) := by
    apply sup_le
    · apply Ideal.span_le.mpr
      intro P hP
      rcases Set.mem_singleton_iff.mp hP with rfl
      change eval (Sum.elim x y) (rename Sum.inl ((labels t).factor i)) = 0
      rw [eval_rename]
      exact hi
    · apply Ideal.span_le.mpr
      intro P hP
      rcases Set.mem_singleton_iff.mp hP with rfl
      change eval (Sum.elim x y) (rename Sum.inr ((labels u).factor j)) = 0
      rw [eval_rename]
      exact hj
  exact fun h ↦ hw (hI h)

/-- Existence of an actual moving residue is independent of factor representatives
and ordering. Its proof uses the same raw polynomial, with no rational choices. -/
theorem polynomialResidueDetection_independent_labels
    (labels labels' : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (h : PolynomialResidueDetection D labels) : PolynomialResidueDetection D labels' := by
  intro t u htu hext
  obtain ⟨i, j, hij⟩ := h t u htu hext
  obtain ⟨x, y, w, hx, hy, hw⟩ := D.exists_residue_point labels t u i j hij
  exact D.residue_relation_of_point labels' t u x y w hx hy hw

end TestDecomposition

end StretchedLRFiniteness.Skeleton
