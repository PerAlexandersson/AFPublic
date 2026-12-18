/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Skew Gelfand–Tsetlin patterns

Let `λ/μ` be a skew shape with `r` rows and fix the alphabet `1, …, m`, as in the paper.  A
semistandard tableau `T` of shape `λ/μ` is recorded by the array
`x (i, j) = μ_j + #{entries ≤ i in row j}` for levels `0 ≤ i ≤ m` and rows `j` (`PROOF.md`,
Section 1; rows are indexed by `Fin r`, so the paper's row `j + 1` is row `j` here).  The arrays
that arise are the integral *skew Gelfand–Tsetlin patterns* (`SkewGT.IsPattern`):

* `x (0, j) = μ_j` and `x (m, j) = λ_j`;
* `x (i, j) ≤ x (i + 1, j)`: rows grow with the level;
* `x (i + 1, j + 1) ≤ x (i, j)`: interlacing, i.e. strictly increasing columns.

The *content* vector `(α_1, …, α_m)` of a pattern is `α_i = ∑_j (x (i, j) - x (i - 1, j))`;
as a function on `Fin m` it is stored with an index shift, `SkewGT.content x i = α_{i+1}`.  The
conditions are homogeneous linear inequalities in the array and the boundary, so patterns are
closed under addition and scaling (`SkewGT.isPattern_add`, `SkewGT.isPattern_nsmul`).

Arrays are functions on `Fin (m + 1) × Fin r`, so the polytope of patterns is a subset of the
coordinate space `R^{(m+1) r}`.
-/

@[expose] public section

open Finset

namespace SkewGT

variable {R : Type*} {m r : ℕ}

/-- `x` is a skew Gelfand–Tsetlin pattern of shape `λ/μ` with `m` letters: the boundary levels
are `μ` and `λ`, rows grow with the level, and consecutive rows interlace. -/
structure IsPattern [Preorder R] (lam μ : Fin r → R) (x : Fin (m + 1) × Fin r → R) : Prop where
  /-- Level `0` is `μ`. -/
  zero_level : ∀ j, x (0, j) = μ j
  /-- Level `m` is `λ`. -/
  last_level : ∀ j, x (Fin.last m, j) = lam j
  /-- Every row grows with the level. -/
  le_succ : ∀ (i : Fin m) j, x (i.castSucc, j) ≤ x (i.succ, j)
  /-- Interlacing of consecutive rows (strictly increasing columns). -/
  succ_le : ∀ (i : Fin m) (j j' : Fin r), (j' : ℕ) = j + 1 → x (i.succ, j') ≤ x (i.castSucc, j)

/-- The content of an array: `content x i = ∑_j (x (i + 1, j) - x (i, j))` is the number of
entries equal to the letter `i + 1` (the content vector `(α_1, …, α_m)` stored on `Fin m`). -/
def content [AddCommGroup R] (x : Fin (m + 1) × Fin r → R) (i : Fin m) : R :=
  ∑ j, (x (i.succ, j) - x (i.castSucc, j))

section Basic

variable [Preorder R] {lam μ : Fin r → R} {x : Fin (m + 1) × Fin r → R}

/-- Rows of a pattern grow weakly with the level. -/
theorem IsPattern.monotone (hx : IsPattern lam μ x) (j : Fin r) :
    Monotone fun i : Fin (m + 1) => x (i, j) :=
  Fin.monotone_iff_le_succ.2 fun i => hx.le_succ i j

/-- Every entry of a pattern lies between `μ_j` and `λ_j`. -/
theorem IsPattern.zero_le (hx : IsPattern lam μ x) (i : Fin (m + 1)) (j : Fin r) :
    μ j ≤ x (i, j) :=
  (hx.zero_level j).ge.trans (hx.monotone j (Fin.zero_le i))

/-- Every entry of a pattern lies between `μ_j` and `λ_j`. -/
theorem IsPattern.le_last (hx : IsPattern lam μ x) (i : Fin (m + 1)) (j : Fin r) :
    x (i, j) ≤ lam j :=
  (hx.monotone j (Fin.le_last i)).trans (hx.last_level j).le

/-- The boundary of a pattern is a skew shape: `μ_j ≤ λ_j`. -/
theorem IsPattern.le_lam (hx : IsPattern lam μ x) (j : Fin r) : μ j ≤ lam j :=
  (hx.zero_le 0 j).trans (hx.le_last 0 j)

/-- The zero array is a pattern of the empty shape. -/
theorem isPattern_zero [Zero R] :
    IsPattern (0 : Fin r → R) 0 (0 : Fin (m + 1) × Fin r → R) where
  zero_level _ := rfl
  last_level _ := rfl
  le_succ _ _ := le_rfl
  succ_le _ _ _ _ := le_rfl

end Basic

section Ordered

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Patterns are closed under addition. -/
theorem isPattern_add {lam μ lam' μ' : Fin r → R} {x y : Fin (m + 1) × Fin r → R}
    (hx : IsPattern lam μ x) (hy : IsPattern lam' μ' y) :
    IsPattern (lam + lam') (μ + μ') (x + y) where
  zero_level j := by simp [hx.zero_level j, hy.zero_level j]
  last_level j := by simp [hx.last_level j, hy.last_level j]
  le_succ i j := add_le_add (hx.le_succ i j) (hy.le_succ i j)
  succ_le i j j' h := add_le_add (hx.succ_le i j j' h) (hy.succ_le i j j' h)

/-- Patterns are closed under scaling by natural numbers. -/
theorem isPattern_nsmul {lam μ : Fin r → R} {x : Fin (m + 1) × Fin r → R}
    (hx : IsPattern lam μ x) (n : ℕ) : IsPattern (n • lam) (n • μ) (n • x) where
  zero_level j := by simp [hx.zero_level j]
  last_level j := by simp [hx.last_level j]
  le_succ i j := nsmul_le_nsmul_right (hx.le_succ i j) n
  succ_le i j j' h := nsmul_le_nsmul_right (hx.succ_le i j j' h) n

end Ordered

section Content

variable [AddCommGroup R]

/-- Content is additive. -/
@[simp]
theorem content_add (x y : Fin (m + 1) × Fin r → R) : content (x + y) = content x + content y := by
  ext i
  simp only [content, Pi.add_apply, add_sub_add_comm, sum_add_distrib]

/-- The zero array has zero content. -/
@[simp]
theorem content_zero : content (0 : Fin (m + 1) × Fin r → R) = 0 := by
  ext i
  simp [content]

/-- Content commutes with scaling by natural numbers. -/
@[simp]
theorem content_nsmul (x : Fin (m + 1) × Fin r → R) (n : ℕ) : content (n • x) = n • content x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, content_add, ih, succ_nsmul]

end Content

end SkewGT
