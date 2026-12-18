/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleJointSplit
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.GenericProjective
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupSections
import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric

/-! # Assigning the test factors to the original groups -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- The embedding of each actual test has no variable identifications. -/
theorem jointTestEmbedding_injective (j : Fin D.count) :
    Function.Injective (D.jointTestEmbedding j) := by
  apply Sum.map_injective.mpr
  exact ⟨D.sourceTestEmbedding_injective j, Function.injective_id⟩

/-- No full test factor vanishes in the joint split-source ring. -/
theorem jointTest_ne_zero (j : Fin D.count) :
    rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing) ≠ 0 := by
  intro hz
  exact (D.test j).determinantPolynomial_ne_zero
    (rename_injective _ (D.jointTestEmbedding_injective j) (hz.trans (map_zero _).symm))

/-- Every reference group product is a nonzero polynomial. -/
theorem jointGroupTests_ne_zero (g : Fin D.groupCount) : D.jointGroupTests g ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split_ifs
  · exact D.jointTest_ne_zero j
  · exact one_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero source guard makes the full split target section nonzero. -/
theorem exists_split_source_guard :
    ∃ d : MvPolynomial (Σ j, RepVar (D.dimension j)) ℂ, d ≠ 0 ∧
      ∀ x, eval x d ≠ 0 →
        targetDeterminant D.indexing (D.splitSourceRep (D.sourceTuple x)) ≠ 0 := by
  classical
  let T : D.SplitJointRing := ∏ j,
    rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing)
  have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ D.jointTest_ne_zero j
  have hex : ∃ z, eval z T ≠ 0 := by
    by_contra! hz
    exact hT (MvPolynomial.funext fun z ↦ by simpa only [map_zero] using hz z)
  obtain ⟨z, hz⟩ := hex
  let y : RepVar p.target → ℂ := fun b ↦ z (Sum.inr b)
  let d := specializeRight y T
  have hd : d ≠ 0 := by
    intro hd
    have he := eval_specializeRight T (fun s ↦ z (Sum.inl s)) y
    have hez : Sum.elim (fun s ↦ z (Sum.inl s)) y = z := by
      funext v
      cases v <;> rfl
    rw [hez] at he
    apply hz
    rw [← he]
    change eval _ d = 0
    rw [hd, map_zero]
  refine ⟨d, hd, ?_⟩
  intro x hx
  have hs : specializeRight x (rename Sum.swap T) =
      ∏ j, targetDeterminant (D.test j).indexing (D.sourceTuple x j) := by
    simp only [T, map_prod, D.source_specialize_jointTest]
  have hprod : (∏ j, targetDeterminant (D.test j).indexing (D.sourceTuple x j)) ≠ 0 := by
    intro hzprod
    have he := eval_specializeSource T x y
    rw [hs, hzprod, map_zero] at he
    apply hx
    exact (eval_specializeRight T x y).trans he.symm
  obtain ⟨ε, hε⟩ := D.targetDeterminant_splitSourceRep
  rw [hε]
  exact (smul_eq_zero_iff_eq ε).not.mpr hprod

set_option backward.isDefEq.respectTransparency false in
/-- Squarefree section uniqueness spreads to an identity over the source field.
The zero-restriction case will give divisibility trivially and needs no localization. -/
theorem associated_jointGroupTests_generic_flip (hp : p.IsReduced) (g : Fin D.groupCount)
    (hG : D.jointSplit (D.groupPolynomial g) ≠ 0) :
    Associated (genericRight (rename Sum.swap (D.jointSplit (D.groupPolynomial g))))
      (genericRight (rename Sum.swap (D.jointGroupTests g))) := by
  obtain ⟨d, hd, hguard⟩ := D.exists_split_source_guard
  apply associated_generic_flip_of_source_specializations hG (D.jointGroupTests_ne_zero g) hd
  intro x hx
  rw [D.source_specialize_jointSplit, D.source_specialize_jointGroupTests]
  exact D.associated_group_splitSource hp (D.sourceTuple x) (hguard x hx) g

/-- Every mixed joint factor of an original reduced test belongs to its assigned group. -/
theorem joint_factor_dvd_assigned_group (hp : p.IsReduced) (j : Fin D.count)
    {F : MvPolynomial (RepVar (D.dimension j) ⊕ RepVar p.target) ℂ}
    (hF : Irreducible F) (hFP : F ∣ (D.test j).polynomial) :
    rename (D.jointTestEmbedding j) F ∣ D.jointSplit (D.groupPolynomial (D.group j)) := by
  classical
  by_cases hG : D.jointSplit (D.groupPolynomial (D.group j)) = 0
  · rw [hG]
    exact dvd_zero _
  apply dvd_of_associated_generic_flip
    (irreducible_rename_of_injective _ (D.jointTestEmbedding_injective j) hF).prime
  · exact not_isUnit_generic_flip_rename_source (D.sourceTestEmbedding j)
      (D.sourceTestEmbedding_injective j) hF.ne_zero
      ((D.test j).not_isUnit_generic_flip_of_dvd hF.not_isUnit hFP)
  · have hd : F ∣ determinantPolynomial (D.test j).indexing :=
      hFP.trans ((D.test j).factorization ▸ dvd_mul_left _ _)
    have he := map_dvd (rename (D.jointTestEmbedding j)) hd
    exact he.trans ((show
      rename (D.jointTestEmbedding j) (determinantPolynomial (D.test j).indexing) ∣
        D.jointGroupTests (D.group j) from by
          unfold jointGroupTests
          have hh := Finset.dvd_prod_of_mem
            (fun k : Fin D.count ↦ if D.group k = D.group j then
              rename (D.jointTestEmbedding k) (determinantPolynomial (D.test k).indexing)
              else 1) (Finset.mem_univ j)
          simpa only [ite_eq_left] using hh))
  · exact D.associated_jointGroupTests_generic_flip hp (D.group j) hG

set_option maxHeartbeats 800000 in
-- Renaming dependent source indices across the two function fields is expensive.
set_option backward.isDefEq.respectTransparency false in
/-- The irreducible rational generic test divides its assigned group restriction. -/
theorem rational_test_dvd_assigned_group (hp : p.IsReduced) (j : Fin D.count) :
    rename (D.sourceTestEmbedding j) (atGenericTarget (D.test j).polynomial) ∣
      genericRight (D.jointSplit (D.groupPolynomial (D.group j))) := by
  have hi : Irreducible (genericRight (D.test j).polynomial) := by
    rw [genericRight_eq_atGenericTarget]
    exact D.generic_irreducible j
  obtain ⟨F, hF, hFP, ha⟩ :=
    exists_irreducible_joint_factor_of_irreducible_genericRight hi
  have hd := map_dvd genericRight (D.joint_factor_dvd_assigned_group hp j hF hFP)
  change genericRight (rename (Sum.map (D.sourceTestEmbedding j) id) F) ∣ _ at hd
  rw [genericRight_rename_source] at hd
  have ha' := ha.map (rename (R := TargetFunctionField p.target) (D.sourceTestEmbedding j))
  simp only [genericRight_eq_atGenericTarget] at ha'
  rw [genericRight_eq_atGenericTarget F] at hd
  exact ha'.symm.dvd.trans hd

end StretchedLRFiniteness.Skeleton.TestDecomposition
