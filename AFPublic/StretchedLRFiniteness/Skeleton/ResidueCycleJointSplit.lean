/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupVanishing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupSections
import AFPublic.Shared.RingTheory.MvPolynomial.GenericProjective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Joint polynomial restriction to the universal split source -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- The joint coordinate ring of all independent test sources and the common target. -/
abbrev SplitJointRing := MvPolynomial
  ((Σ j, RepVar (D.dimension j)) ⊕ RepVar p.target) ℂ

/-- The actual source restriction before localizing either coordinate block. -/
def jointSplit : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ →+* D.SplitJointRing :=
  eval₂Hom C (Sum.elim (fun a ↦ rename Sum.inl (D.splitSourceCoordinate (K := ℂ) a))
    (fun b ↦ X (Sum.inr b)))

/-- Include one original test source in the independent source product. -/
def sourceTestEmbedding (j : Fin D.count) :
    RepVar (D.dimension j) → Σ j, RepVar (D.dimension j) := fun a ↦ ⟨j, a⟩

/-- The source inclusion has no variable identifications. -/
theorem sourceTestEmbedding_injective (j : Fin D.count) :
    Function.Injective (D.sourceTestEmbedding j) := by
  intro a b h
  exact @sigma_mk_injective (Fin D.count) (fun j ↦ RepVar (D.dimension j)) j a b h

/-- One original test shares its target variables with every other test. -/
def jointTestEmbedding (j : Fin D.count) :
    RepVar (D.dimension j) ⊕ RepVar p.target →
      (Σ j, RepVar (D.dimension j)) ⊕ RepVar p.target :=
  Sum.map (D.sourceTestEmbedding j) id

/-- Test coordinates at one point of the independent source product. -/
def sourceTuple (x : (Σ j, RepVar (D.dimension j)) → ℂ)
    (j : Fin D.count) : CoordRep ℂ p.quiver.Vertex (D.dimension j) :=
  (arrowCoords (D.dimension j) (D.dimension j) ℂ).symm (fun a ↦ x ⟨j, a⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Source specialization commutes with the literal joint restriction. -/
theorem source_specialize_jointSplit (x : (Σ j, RepVar (D.dimension j)) → ℂ)
    (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
    specializeRight x (rename Sum.swap (D.jointSplit P)) =
      specializeRight (D.splitSourceEntry (D.sourceTuple x)) (rename Sum.swap P) := by
  have he : (specializeRight x).comp ((rename (R := ℂ) Sum.swap).toRingHom.comp D.jointSplit) =
      (specializeRight (D.splitSourceEntry (D.sourceTuple x))).comp
        (rename (R := ℂ) Sum.swap).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [jointSplit, specializeRight]
    · intro a
      cases a with
      | inl a =>
        simp only [RingHom.comp_apply, jointSplit, eval₂Hom_X', Sum.elim_inl,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, Sum.swap_inl,
          rename_rename]
        change specializeRight x (rename Sum.inr (D.splitSourceCoordinate a)) = _
        simp [splitSourceCoordinate, splitSourceEntry, sourceTuple, specializeRight, apply_ite]
      | inr b => simp [jointSplit, specializeRight]
  exact RingHom.congr_fun he P

set_option backward.isDefEq.respectTransparency false in
/-- Fixing the source variables in one embedded test gives its target determinant. -/
theorem source_specialize_jointTest (x : (Σ j, RepVar (D.dimension j)) → ℂ)
    (j : Fin D.count) :
    specializeRight x (rename Sum.swap
      (rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing))) =
        targetDeterminant (D.test j).indexing (D.sourceTuple x j) := by
  have he : (specializeRight x).comp
      ((rename (R := ℂ) Sum.swap).toRingHom.comp
        (rename (D.jointTestEmbedding j)).toRingHom) =
      (specializeRight (fun a ↦ x ⟨j, a⟩)).comp (rename (R := ℂ) Sum.swap).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [specializeRight]
    · intro a
      cases a <;> simp [specializeRight, jointTestEmbedding, sourceTestEmbedding]
  have hh := RingHom.congr_fun he (determinantPolynomial (D.test j).indexing)
  change specializeRight x (rename Sum.swap
      (rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing))) =
    specializeRight (fun a ↦ x ⟨j, a⟩)
    (rename Sum.swap (determinantPolynomial (D.test j).indexing)) at hh
  rw [← show arrowCoords (D.dimension j) (D.dimension j) ℂ (D.sourceTuple x j) =
    (fun a ↦ x ⟨j, a⟩) from LinearEquiv.apply_symm_apply _ _] at hh
  simpa only [specializeRight_flip_determinantPolynomial] using hh

/-- The reference product retains each test's full determinant and its assigned group. -/
def jointGroupTests (g : Fin D.groupCount) : D.SplitJointRing :=
  ∏ j, if D.group j = g then
    rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing) else 1

/-- The source-specialized reference product is exactly the product in `spans_group`. -/
theorem source_specialize_jointGroupTests (x : (Σ j, RepVar (D.dimension j)) → ℂ)
    (g : Fin D.groupCount) :
    specializeRight x (rename Sum.swap (D.jointGroupTests g)) =
      ∏ j, if D.group j = g then
        targetDeterminant (D.test j).indexing (D.sourceTuple x j) else 1 := by
  classical
  simp only [jointGroupTests, map_prod, apply_ite, map_one, source_specialize_jointTest]

end StretchedLRFiniteness.Skeleton.TestDecomposition
