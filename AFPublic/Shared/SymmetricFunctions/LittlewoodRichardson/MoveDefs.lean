/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.RationalPolytope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Moves between Littlewood–Richardson patterns: definitions

In the coordinates of `SkewGT.lrPolytope`, hive heights are row prefix sums. A move changes
every coordinate and every diagonal hive difference by at most one. Every proper cycle of
Bürgisser and Ikenmeyer gives a move; moves are more general (unions of cycles, and the third
hive direction is not constrained).

## Main declarations

* `SkewGT.diagDiff`, `SkewGT.IsLRStep`: moves.
* `SkewGT.LRConnected`: a consequence, in these coordinates, of the Connectedness Theorem of
  Bürgisser and Ikenmeyer (arXiv:1204.2484). Not proved; `SkewGT.lrMoveSpanning` proves the
  weaker `LRMoveSpanning`, which is all that finiteness needs.
* `SkewGT.LRMoveSpanning`: moves span the direction space of every LR polytope.
-/

public section

namespace SkewGT

variable {m r : ℕ}

/-- Change of the hive height along the chart diagonal `(a, t) → (a + 1, t + 1)`. -/
@[expose]
def diagDiff (c : Fin (m + 1) × Fin r → ℤ) (a : Fin m) (t : Fin r) : ℤ :=
  ∑ j ∈ Finset.Iic t, c (a.succ, j) - ∑ j ∈ Finset.Iio t, c (a.castSucc, j)

/-- A move: every coordinate and every diagonal hive difference changes by at most one. -/
@[expose]
def IsLRStep (c : Fin (m + 1) × Fin r → ℤ) : Prop :=
  (∀ γ, |c γ| ≤ 1) ∧ ∀ a t, |diagDiff c a t| ≤ 1

/-- Any two integral points of an LR polytope are joined by moves inside the polytope. This
follows from the Connectedness Theorem of Bürgisser and Ikenmeyer (arXiv:1204.2484,
`thm:connectedness`) after translating hive coordinates; it is not proved here. -/
@[expose]
def LRConnected : Prop :=
  ∀ (r : ℕ) (lam μ ν : YoungDiagram), lam.colLen 0 ≤ r → μ.colLen 0 ≤ r → ν.colLen 0 ≤ r →
    ∀ z z' : Fin (r + 1) × Fin r → ℤ,
      (fun γ => (z γ : ℚ)) ∈ lrPolytope (fun j => (shapeVec r ν j : ℚ))
        (fun j => (shapeVec r lam j : ℚ)) (fun j => (shapeVec r μ j : ℚ)) →
      (fun γ => (z' γ : ℚ)) ∈ lrPolytope (fun j => (shapeVec r ν j : ℚ))
        (fun j => (shapeVec r lam j : ℚ)) (fun j => (shapeVec r μ j : ℚ)) →
      Relation.ReflTransGen (fun a b : Fin (r + 1) × Fin r → ℤ =>
        (fun γ => (b γ : ℚ)) ∈ lrPolytope (fun j => (shapeVec r ν j : ℚ))
          (fun j => (shapeVec r lam j : ℚ)) (fun j => (shapeVec r μ j : ℚ)) ∧
        IsLRStep (b - a)) z z'

/-- Moves lying in the direction space of an LR polytope span it. -/
@[expose]
def LRMoveSpanning : Prop :=
  ∀ (r : ℕ) (lam μ ν : YoungDiagram), lam.colLen 0 ≤ r → μ.colLen 0 ≤ r → ν.colLen 0 ≤ r →
    vectorSpan ℚ
        (lrRationalPolytope (shapeVec r ν) (shapeVec r lam) (shapeVec r μ)).toSet ≤
      Submodule.span ℚ ((fun (c : Fin (r + 1) × Fin r → ℤ) γ => (c γ : ℚ)) ''
        {c | IsLRStep c ∧ (fun γ => (c γ : ℚ)) ∈ vectorSpan ℚ
          (lrRationalPolytope (shapeVec r ν) (shapeVec r lam) (shapeVec r μ)).toSet})

end SkewGT
