/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleMovingDetection
import Mathlib.Tactic
import AFPublic.Shared.GroupTheory.GroupAction.FiniteRelation

/-! # Edgewise actual residues, without a universal residue system -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Association invariance is equivariance for the canonical tagged label actions. -/
theorem edgeInvariant (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial) (t u : Fin
  D.count)
    (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) (i : (labels t).Label) (j : (labels u).Label) :
    D.polynomialResidueRelation labels t u (g • i).index (g • j).index ↔
      D.polynomialResidueRelation labels t u i.index j.index := by
  exact (D.polynomialResidueRelation_invariant labels t u g _ _ _ _ ((labels t).smul_factor g i)
    ((labels u).smul_factor g j)).symm

/-- Each nonempty residue relation meets every row and column, by transitivity. -/
theorem edgeSurjective (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial) (t u : Fin
  D.count) (hne : ∃ i j, D.polynomialResidueRelation labels t u i j) :
    (∀ i, ∃ j, D.polynomialResidueRelation labels t u i j) ∧ (∀ j, ∃ i,
      D.polynomialResidueRelation labels t u i j) := by
  let : MulAction.IsPretransitive
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) (labels t).Label :=
    (labels t).isPretransitive_galoisAction (D.generic_irreducible t)
  let : MulAction.IsPretransitive
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) (labels u).Label :=
    (labels u).isPretransitive_galoisAction (D.generic_irreducible u)
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨hrow, hcol⟩ := MulAction.invariantRelation_surjective
    (fun (i : (labels t).Label) (j : (labels u).Label) ↦ D.polynomialResidueRelation labels t u
      i.index j.index)
    (D.edgeInvariant labels t u) ⟨⟨i⟩, ⟨j⟩, hij⟩
  constructor
  · intro i
    obtain ⟨j, hj⟩ := hrow ⟨i⟩
    exact ⟨j.index, hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hcol ⟨j⟩
    exact ⟨i.index, hi⟩

/-- Properness is the only additional relation property needed to fill `TestRelation`. -/
theorem edgeTestRelation (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial) (t u : Fin
  D.count) (hgroups : D.group t ≠ D.group u)
    (hExt : D.extArrow t u)
    (hne : ∃ i j, D.polynomialResidueRelation labels t u i j) (hproper : ¬ ∀ i j,
      D.polynomialResidueRelation labels t u i j) :
    Nonempty (TestRelation p) := by
  classical
  let : MulAction.IsPretransitive
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) (labels u).Label :=
    (labels u).isPretransitive_galoisAction (D.generic_irreducible u)
  obtain ⟨i, j, hij⟩ := hne
  let R (i : (labels t).Label) (j : (labels u).Label) := D.polynomialResidueRelation labels t u
    i.index j.index
  obtain ⟨l, hl, hlm, hcard⟩ := MulAction.invariantRelation_column_card R
    (D.edgeInvariant labels t u) ⟨⟨i⟩, ⟨j⟩, hij⟩
    (fun h ↦ hproper (fun i j ↦ h ⟨i⟩ ⟨j⟩))
  obtain ⟨χ, hχ₀, hχ⟩ := (labels t).exists_common_character
  refine ⟨{
    decomposition := D
    row := t
    column := u
    different_groups := hgroups
    extension := hExt
    rowLabels := labels t
    columnLabels := labels u
    rowCharacter := χ
    character_nonzero := hχ₀
    character := hχ
    relation := D.polynomialResidueRelation labels t u
    columnSize := l
    positive := hl
    proper := by simpa using hlm
    column_count := ?_
    columns_nonempty := (labels u).count_pos (D.generic_irreducible u)
    invariant := D.polynomialResidueRelation_invariant labels t u }⟩
  intro j
  let e : {i : (labels t).Label // R i ⟨j⟩} ≃
      {i : Fin (labels t).count // D.polynomialResidueRelation labels t u i j} :=
    { toFun := fun i ↦ ⟨i.val.index, i.property⟩
      invFun := fun i ↦ ⟨⟨i.val⟩, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).symm.trans (hcard ⟨j⟩)

end TestDecomposition

variable {p : Pair} {D : TestDecomposition p}
  (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)

/-- Combinatorial data of a cycle with compatible geometric labels. -/
structure EdgeLabelledCycle (t u : Fin D.count) where
  length : ℕ
  length_ge_two : 2 ≤ length
  next : Equiv.Perm (Fin length)
  cyclic : MvPolynomial.IsCycleSuccessor next
  test : Fin length → Fin D.count
  simple : Function.Injective test
  arrow : ∀ i, D.extArrow (test i) (test (next i))
  crossing : ∃ i, test i = t ∧ test (next i) = u
  label : ∀ i, Fin (labels (test i)).count
  related : ∀ i, D.polynomialResidueRelation labels (test i) (test (next i)) (label i) (label
    (next i))

end StretchedLRFiniteness.Skeleton
