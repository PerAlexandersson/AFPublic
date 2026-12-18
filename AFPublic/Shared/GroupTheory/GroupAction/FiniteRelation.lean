/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
import Mathlib.Tactic
public import Mathlib.Algebra.Group.Action.Pretransitive

/-!
# Finite invariant relations

## Main declarations

* `MulAction.invariantRelation_surjective`: nonempty invariant relations between transitive
  sets meet every row and column.
* `MulAction.invariantRelation_column_card`: positive, constant, proper column cardinality.

These are the finite group-action arguments used in companion `core-lemma-3`.
The acting group need not be finite.
-/

@[expose] public section

namespace MulAction

variable {G I J : Type*} [Group G] [MulAction G I] [MulAction G J]

/-- Transitivity turns a single related pair into surjectivity on both projections. -/
theorem invariantRelation_surjective [IsPretransitive G I] [IsPretransitive G J]
    (R : I → J → Prop) (hR : ∀ (g : G) i j, R (g • i) (g • j) ↔ R i j)
    (hne : ∃ i j, R i j) : (∀ i, ∃ j, R i j) ∧ (∀ j, ∃ i, R i j) := by
  obtain ⟨i₀, j₀, h₀⟩ := hne
  constructor
  · intro i
    obtain ⟨g, hg⟩ := exists_smul_eq G i₀ i
    exact ⟨g • j₀, hg ▸ (hR g i₀ j₀).mpr h₀⟩
  · intro j
    obtain ⟨g, hg⟩ := exists_smul_eq G j₀ j
    exact ⟨g • i₀, hg ▸ (hR g i₀ j₀).mpr h₀⟩

/-- Acting by an element gives an equivalence of the corresponding relation fibers. -/
def invariantRelation_fiberEquiv (R : I → J → Prop)
    (hR : ∀ (g : G) i j, R (g • i) (g • j) ↔ R i j) (g : G) (j : J) :
    {i // R i j} ≃ {i // R i (g • j)} where
  toFun i := ⟨g • i.val, (hR g i.val j).mpr i.property⟩
  invFun i := ⟨g⁻¹ • i.val, by
    have h := (hR g⁻¹ i.val (g • j)).mpr i.property
    simpa using h⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

/-- A nonempty proper invariant relation has constant positive proper column size.
Only column transitivity is needed for this numerical conclusion. -/
theorem invariantRelation_column_card [Fintype I] [IsPretransitive G J]
    (R : I → J → Prop) (hR : ∀ (g : G) i j, R (g • i) (g • j) ↔ R i j)
    (hne : ∃ i j, R i j) (hproper : ¬ ∀ i j, R i j) :
    ∃ l : ℕ, 0 < l ∧ l < Fintype.card I ∧ ∀ j, Nat.card {i // R i j} = l := by
  classical
  obtain ⟨i₀, j₀, h₀⟩ := hne
  have hcard (j j' : J) : Nat.card {i // R i j} = Nat.card {i // R i j'} := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G j j'
    exact Nat.card_congr (invariantRelation_fiberEquiv R hR g j)
  refine ⟨Nat.card {i // R i j₀}, ?_, ?_, fun j ↦ hcard j j₀⟩
  · let : Nonempty {i // R i j₀} := ⟨⟨i₀, h₀⟩⟩
    exact Nat.card_pos
  · push Not at hproper
    obtain ⟨i, j, hij⟩ := hproper
    rw [hcard j₀ j, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt hij

end MulAction
