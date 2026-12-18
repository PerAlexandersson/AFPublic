/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.ScalarDescent
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleModelAssembly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Primitive geometric labels avoid every source-only denominator -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

namespace GeometricFactorLabels

variable {σ τ : Type} {P : MvPolynomial (σ ⊕ τ) ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- A base-defined divisor containing one geometric label contains the entire Galois
orbit. Distinctness and completeness then descend divisibility to the rational field. -/
theorem dvd_base_iff (labels : GeometricFactorLabels P)
    (hi : Irreducible (atGenericTarget P)) (i : Fin labels.count)
    (d : MvPolynomial σ (FractionRing (MvPolynomial τ ℂ))) :
    labels.factor i ∣ map (algebraMap (FractionRing (MvPolynomial τ ℂ))
      (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)))) d ↔ atGenericTarget P ∣ d := by
  classical
  let F := FractionRing (MvPolynomial τ ℂ)
  let L := AlgebraicClosure F
  constructor
  · intro hd
    let : MulAction.IsPretransitive (L ≃ₐ[F] L) labels.Label :=
      labels.isPretransitive_galoisAction hi
    have hall (j : Fin labels.count) : labels.factor j ∣ map (algebraMap F L) d := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (L ≃ₐ[F] L)
        (⟨i⟩ : labels.Label) (⟨j⟩ : labels.Label)
      have ha := labels.smul_factor g (⟨i⟩ : labels.Label)
      rw [hg] at ha
      have hm := map_dvd (map g.toRingHom) hd
      have he : map g.toRingHom (map (algebraMap F L) d) = map (algebraMap F L) d := by
        ext e
        simp [coeff_map]
      rw [he] at hm
      exact ha.symm.dvd.trans hm
    have hprod : (∏ j, labels.factor j) ∣ map (algebraMap F L) d := by
      apply Fintype.prod_dvd_of_isRelPrime ?_ hall
      intro a b hab
      apply (labels.irreducible a).isRelPrime_iff_not_dvd.mpr
      intro hd
      exact hab (labels.distinct _ _
        ((labels.irreducible a).associated_of_dvd (labels.irreducible b) hd))
    apply (map_dvd_map_iff_of_field (L := L) (atGenericTarget P) d).mp
    exact labels.complete.dvd.trans hprod
  · intro hd
    have hl : labels.factor i ∣ atGeometricGenericTarget P :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans labels.complete.symm.dvd
    exact hl.trans (map_dvd (map (algebraMap F L)) hd)

/-- Complete distinct irreducible labels make their geometric equation squarefree. -/
theorem squarefree (labels : GeometricFactorLabels P) :
    Squarefree (atGeometricGenericTarget P) := by
  classical
  apply labels.complete.squarefree_iff.mpr
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a _ b _ hab
    apply (labels.irreducible a).isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hab (labels.distinct _ _
      ((labels.irreducible a).associated_of_dvd (labels.irreducible b) hd))
  · intro a _
    exact (labels.irreducible a).squarefree

end GeometricFactorLabels

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine source gcd forbids every geometric reduced label from dividing a
nonzero polynomial defined only over the original complex source coordinates. -/
theorem label_not_dvd_source_polynomial
    (labels : ∀ j, GeometricFactorLabels (D.test j).polynomial)
    (t : Fin D.count) (i : Fin (labels t).count)
    {d : MvPolynomial (RepVar (D.dimension t)) ℂ} (hd : d ≠ 0) :
    ¬ (labels t).factor i ∣ map (algebraMap ℂ (TargetAlgebraicClosure p.target)) d := by
  intro hdiv
  have he : map (algebraMap ℂ (TargetAlgebraicClosure p.target)) d =
      map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
        (map (algebraMap ℂ (TargetFunctionField p.target)) d) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq ℂ (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)]
  rw [he] at hdiv
  have hp := ((labels t).dvd_base_iff (D.generic_irreducible t) i _).mp hdiv
  have hr := isRelPrime_genericRight_map_of_primitive
    (P := (D.test t).polynomial)
    (fun r hr ↦ (D.test t).isUnit_of_rename_inl_dvd hr) hd
  rw [genericRight_eq_atGenericTarget] at hr
  exact (D.generic_irreducible t).not_isUnit (hr dvd_rfl hp)

set_option backward.isDefEq.respectTransparency false in
/-- Every reduced geometric label occurs only once even in the full test determinant.
Primitivity excludes a second occurrence from the removed source gcd. -/
theorem label_simple_full_test
    (labels : ∀ j, GeometricFactorLabels (D.test j).polynomial)
    (t : Fin D.count) (i : Fin (labels t).count) :
    ¬ (labels t).factor i * (labels t).factor i ∣
      atGeometricGenericTarget (determinantPolynomial (D.test t).indexing) := by
  have hg : atGeometricGenericTarget (rename Sum.inl (D.test t).gcd) =
      map (algebraMap ℂ (TargetAlgebraicClosure p.target)) (D.test t).gcd := by
    rw [atGeometricGenericTarget_eq_eval₂, eval₂Hom_rename]
    change eval₂Hom (C.comp (algebraMap ℂ (TargetAlgebraicClosure p.target))) X _ = _
    rw [← map_eq_eval₂Hom_C_comp]
  have he : atGeometricGenericTarget (determinantPolynomial (D.test t).indexing) =
      map (algebraMap ℂ (TargetAlgebraicClosure p.target)) (D.test t).gcd *
        atGeometricGenericTarget (D.test t).polynomial := by
    rw [(D.test t).factorization]
    simp only [atGeometricGenericTarget, atGenericTarget, map_mul] at hg ⊢
    rw [hg]
  rw [he]
  intro hdiv
  exact D.label_not_dvd_source_polynomial labels t i (D.test t).isGcd.1
    ((labels t).squarefree.dvd_of_squarefree_of_mul_dvd_mul_left hdiv)

end TestDecomposition

end StretchedLRFiniteness.Skeleton
