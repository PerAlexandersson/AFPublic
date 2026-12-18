/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-!
# Polyhedra cut out by integral inequality systems

Definitions shared by the fixed-normal finiteness theorem and the compression of a rational
polytope to its actual dimension.

## Main declarations

* `LatticeCount.IsBoxBounded`: bounded in every coordinate.
* `LatticeCount.cutSet`: the polyhedron of a set of integral inequalities `v · x ≤ e`.
* `LatticeCount.IsSmallSystem`: normals in `{-L, …, L}^d` and nonnegative right-hand sides.
* `LatticeCount.modSet`, `LatticeCount.modCount`: points of a dilate in the lattice
  `{y | s · y ∈ ℤ for all s ∈ S}`, and their number.
-/

@[expose] public section

open scoped Pointwise

namespace LatticeCount

variable {ι : Type*} {d : ℕ}

/-- Bounded in every coordinate. -/
def IsBoxBounded (S : Set (ι → ℚ)) : Prop := ∃ B : ℚ, ∀ x ∈ S, ∀ j, |x j| ≤ B

/-- The polyhedron cut out by a set of integral inequalities `v · x ≤ e`. -/
def cutSet (T : Set ((Fin d → ℤ) × ℤ)) : Set (Fin d → ℚ) :=
  {x | ∀ t ∈ T, ∑ i, (t.1 i : ℚ) * x i ≤ t.2}

/-- Normals in `{-L, …, L}^d`, nonnegative right-hand sides. -/
def IsSmallSystem (L : ℕ) (T : Set ((Fin d → ℤ) × ℤ)) : Prop :=
  ∀ t ∈ T, (∀ i, |t.1 i| ≤ (L : ℤ)) ∧ 0 ≤ t.2

/-- Points of `N • Q` in the lattice `{y | ∀ s ∈ S, s · y ∈ ℤ}`. -/
def modSet (Q : Set (Fin d → ℚ)) (S : Set (Fin d → ℤ)) (N : ℕ) : Set (Fin d → ℚ) :=
  {y | y ∈ (N : ℚ) • Q ∧ ∀ s ∈ S, ∃ z : ℤ, ∑ i, (s i : ℚ) * y i = z}

/-- The number of points of `modSet Q S N` (`0` if infinite). -/
noncomputable def modCount (Q : Set (Fin d → ℚ)) (S : Set (Fin d → ℤ)) (N : ℕ) : ℕ :=
  (modSet Q S N).ncard

end LatticeCount
