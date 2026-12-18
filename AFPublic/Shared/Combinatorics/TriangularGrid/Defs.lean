/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Basic
import Mathlib.Tactic
public import Mathlib.Data.Rat.Defs

/-!
# The triangular grid: heights, rhombi, darts and walks

The vertices of the triangular lattice are `ℤ × ℤ`, with six unit directions `u k`,
`k : ZMod 6`. A height function `h` has a slack on every rhombus; hives are height
functions with nonnegative slacks on a triangle. Darts are directed crossings of edges and
are the steps of the walk of Bürgisser and Ikenmeyer (arXiv:1204.2484, §8).

## Main declarations

* `TriGrid.u`, `TriGrid.slack`, `TriGrid.Tri`, `TriGrid.Inner`, `TriGrid.RhombIn`.
* `TriGrid.IsHive`, `TriGrid.Flat`.
* `TriGrid.Dart` with the turns `Dart.ccw`, `Dart.cw`; `TriGrid.Supp`, `Dart.negRhomb`.
* `TriGrid.edgeNorm`, `TriGrid.ClosedWalk`, `TriGrid.WalkData`, `TriGrid.State`.
-/

@[expose] public section

namespace TriGrid

/-- Vertices of the triangular lattice. -/
abbrev Vtx : Type := ℤ × ℤ

/-- The six unit directions; `u (k + 1)` is `u k` turned by 60°. -/
def u : ZMod 6 → Vtx := ![(0, 1), (1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0)]

/-- Slack of the rhombus with short diagonal `p, p + u k`. -/
def slack {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx) (k : ZMod 6) : R :=
  h p + h (p + u k) - h (p + u (k + 1)) - h (p + u (k - 1))

/-- The hive triangle of size `n`. -/
def Tri (n : ℕ) : Set Vtx := {v | 0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ (n : ℤ)}

/-- The interior of the hive triangle. -/
def Inner (n : ℕ) : Set Vtx := {v | 0 < v.1 ∧ v.1 < v.2 ∧ v.2 < (n : ℤ)}

/-- The rhombus with short diagonal `p, p + u k` lies in the triangle. -/
def RhombIn (n : ℕ) (p : Vtx) (k : ZMod 6) : Prop :=
  p ∈ Tri n ∧ p + u k ∈ Tri n ∧ p + u (k + 1) ∈ Tri n ∧ p + u (k - 1) ∈ Tri n

/-- A hive: nonnegative slack on every rhombus of the triangle. -/
def IsHive (n : ℕ) (f : Vtx → ℚ) : Prop := ∀ p k, RhombIn n p k → 0 ≤ slack f p k

/-- A flat rhombus of `f`. -/
def Flat (n : ℕ) (f : Vtx → ℚ) (p : Vtx) (k : ZMod 6) : Prop :=
  RhombIn n p k ∧ slack f p k = 0

/-- Directed crossing of the edge `p, p + u k`, with `p` on the left. -/
structure Dart where
  /-- The left endpoint. -/
  p : Vtx
  /-- The direction of the crossed edge. -/
  k : ZMod 6
deriving DecidableEq

/-- Counterclockwise turn: pivot on the left endpoint. -/
def Dart.ccw (D : Dart) : Dart := ⟨D.p, D.k + 1⟩

/-- Clockwise turn: pivot on the right endpoint. -/
def Dart.cw (D : Dart) : Dart := ⟨D.p + u (D.k + 1), D.k - 1⟩

/-- The dart crosses an edge on which `d` decreases from left to right. -/
def Supp (d : Vtx → ℤ) (D : Dart) : Prop := d (D.p + u D.k) < d D.p

/-- The rhombus in which a ccw turn at `D`, or two cw turns at `D`, is negative. -/
def Dart.negRhomb (D : Dart) : Vtx × ZMod 6 := (D.p + u D.k, D.k + 2)

/-- `ℓ¹` norm of the edge differences, each edge once (`0` for infinite support). -/
noncomputable def edgeNorm (d : Vtx → ℤ) : ℤ :=
  ∑ᶠ p : Vtx, ∑ k : Fin 3, |d (p + u (k : ℕ)) - d p|

/-- A cyclic list of darts, each obtained from the previous one by a turn. -/
structure ClosedWalk where
  /-- The darts in order. -/
  darts : List Dart
  ne_nil : darts ≠ []
  chain : ∀ i : Fin darts.length,
    darts[(i.1 + 1) % darts.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ne_nil)) =
        (darts[i]).ccw ∨
      darts[(i.1 + 1) % darts.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ne_nil)) =
        (darts[i]).cw

/-- Data of the walk: a hive and a zero-boundary variation that is flat on its flat rhombi. -/
structure WalkData (n : ℕ) where
  /-- The hive. -/
  f : Vtx → ℚ
  hf : IsHive n f
  /-- The variation. -/
  d : Vtx → ℤ
  hd : ∀ v, v ∉ Inner n → d v = 0
  hflat : ∀ p k, Flat n f p k → slack d p k = 0

/-- A state of the walk: the last dart, whether the last turn was clockwise, and whether it
opened a swerve. -/
structure State where
  /-- The final dart of the last turn. -/
  D : Dart
  /-- The last turn was clockwise. -/
  cw : Bool
  /-- The last turn opened a swerve. -/
  mid : Bool
deriving DecidableEq

/-- The six directions. -/
theorem direction_cases : ∀ k : ZMod 6,
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide

end TriGrid
