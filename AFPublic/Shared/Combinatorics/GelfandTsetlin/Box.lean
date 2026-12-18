/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.GelfandTsetlin.Skew
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Coordinate boxes and flagged GT polytopes

A *box* is a pair `(L, U)` of arrays; an array `x` lies in it when `L ≤ x ≤ U` coordinatewise
(`SkewGT.InBox`).  Row flags are boxes: with letters `1, …, m` and flags `a_j ≤ b_j`, the entries
of row `j` lie in `[a_j, b_j]` exactly when the GT coordinates satisfy the pins
`x (i, j) = μ_j` for `i < a_j` and `x (i, j) = λ_j` for `i ≥ b_j` (`PROOF.md`, Section 1).  For a
pattern these pins are the box `SkewGT.flagBox λ μ a b`, whose other bounds `μ_j ≤ x (i, j) ≤ λ_j`
are redundant (`SkewGT.inBox_flagBox_iff`).

The flagged fixed-content polytope `P(λ/μ, α; a, b)` is `SkewGT.polytope λ μ α a b`.  Boxes,
flag boxes and polytopes are compatible with addition and scaling.
-/

@[expose] public section

namespace SkewGT

variable {R : Type*} {m r : ℕ}

/-- `x` lies in the box `B = (L, U)`: `L ≤ x ≤ U` coordinatewise. -/
def InBox [Preorder R] (B : (Fin (m + 1) × Fin r → R) × (Fin (m + 1) × Fin r → R))
    (x : Fin (m + 1) × Fin r → R) : Prop :=
  B.1 ≤ x ∧ x ≤ B.2

/-- The box of the flag pins (letters `1, …, m`): `x (i, j) = μ_j` for `i < a_j` and
`x (i, j) = λ_j` for `b_j ≤ i`, and otherwise `μ_j ≤ x (i, j) ≤ λ_j`. -/
def flagBox (lam μ : Fin r → R) (a b : Fin r → ℕ) :
    (Fin (m + 1) × Fin r → R) × (Fin (m + 1) × Fin r → R) :=
  (fun γ => if b γ.2 ≤ γ.1 then lam γ.2 else μ γ.2,
    fun γ => if (γ.1 : ℕ) < a γ.2 then μ γ.2 else lam γ.2)

/-- The flagged skew GT polytope `P(λ/μ, α; a, b)`: patterns of shape `λ/μ` with content `α`
(stored on `Fin m` with `α i` the multiplicity of the letter `i + 1`) satisfying the flag pins. -/
def polytope [AddCommGroup R] [Preorder R] (lam μ : Fin r → R) (α : Fin m → R)
    (a b : Fin r → ℕ) : Set (Fin (m + 1) × Fin r → R) :=
  {x | IsPattern lam μ x ∧ content x = α ∧ InBox (flagBox lam μ a b) x}

/-- Membership in a box, coordinatewise. -/
theorem inBox_iff [Preorder R] {B : (Fin (m + 1) × Fin r → R) × (Fin (m + 1) × Fin r → R)}
    {x : Fin (m + 1) × Fin r → R} : InBox B x ↔ ∀ γ, B.1 γ ≤ x γ ∧ x γ ≤ B.2 γ := by
  simp only [InBox, Pi.le_def, ← forall_and]

/-- Membership in the flagged polytope, unfolded. -/
theorem mem_polytope [AddCommGroup R] [Preorder R] {lam μ : Fin r → R} {α : Fin m → R}
    {a b : Fin r → ℕ} {x : Fin (m + 1) × Fin r → R} :
    x ∈ polytope lam μ α a b ↔
      IsPattern lam μ x ∧ content x = α ∧ InBox (flagBox lam μ a b) x :=
  Iff.rfl

section Pins

variable [PartialOrder R] {lam μ : Fin r → R} {x : Fin (m + 1) × Fin r → R}

/-- For a pattern, the flag box consists exactly of the flag pins. -/
theorem inBox_flagBox_iff (hx : IsPattern lam μ x) (a b : Fin r → ℕ) :
    InBox (flagBox lam μ a b) x ↔
      (∀ (i : Fin (m + 1)) j, (i : ℕ) < a j → x (i, j) = μ j) ∧
        ∀ (i : Fin (m + 1)) j, b j ≤ (i : ℕ) → x (i, j) = lam j := by
  rw [inBox_iff]
  constructor
  · intro h
    refine ⟨fun i j hi => ?_, fun i j hi => ?_⟩
    · have := (h (i, j)).2
      simp only [flagBox, hi, ite_true] at this
      exact le_antisymm this (hx.zero_le i j)
    · have := (h (i, j)).1
      simp only [flagBox, hi, ite_true] at this
      exact le_antisymm (hx.le_last i j) this
  · rintro ⟨h1, h2⟩ ⟨i, j⟩
    simp only [flagBox]
    constructor
    · split_ifs with hb
      · exact (h2 i j hb).ge
      · exact hx.zero_le i j
    · split_ifs with ha
      · exact (h1 i j ha).le
      · exact hx.le_last i j

end Pins

section Ordered

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Boxes add: `x ∈ B` and `y ∈ B'` give `x + y ∈ B + B'`. -/
theorem inBox_add {B B' : (Fin (m + 1) × Fin r → R) × (Fin (m + 1) × Fin r → R)}
    {x y : Fin (m + 1) × Fin r → R} (hx : InBox B x) (hy : InBox B' y) :
    InBox (B + B') (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Boxes scale: `x ∈ B` gives `n • x ∈ n • B`. -/
theorem inBox_nsmul {B : (Fin (m + 1) × Fin r → R) × (Fin (m + 1) × Fin r → R)}
    {x : Fin (m + 1) × Fin r → R} (hx : InBox B x) (n : ℕ) : InBox (n • B) (n • x) :=
  ⟨nsmul_le_nsmul_right hx.1 n, nsmul_le_nsmul_right hx.2 n⟩

end Ordered

section Linear

variable [AddCommMonoid R]

/-- Flag boxes are additive in the shape. -/
theorem flagBox_add (lam μ lam' μ' : Fin r → R) (a b : Fin r → ℕ) :
    (flagBox (lam + lam') (μ + μ') a b : (Fin (m + 1) × Fin r → R) × _) =
      flagBox lam μ a b + flagBox lam' μ' a b := by
  ext γ <;> simp only [flagBox, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> rfl

/-- Flag boxes scale with the shape. -/
theorem flagBox_nsmul (lam μ : Fin r → R) (a b : Fin r → ℕ) (n : ℕ) :
    (flagBox (n • lam) (n • μ) a b : (Fin (m + 1) × Fin r → R) × _) =
      n • flagBox lam μ a b := by
  ext γ <;> simp only [flagBox, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> split_ifs <;> rfl

end Linear

section Polytope

variable [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Flagged polytopes add (Minkowski): points of `P(λ/μ, α)` and `P(λ'/μ', α')` with the same
flags sum to a point of `P((λ+λ')/(μ+μ'), α + α')`. -/
theorem add_mem_polytope {lam μ lam' μ' : Fin r → R} {α α' : Fin m → R} {a b : Fin r → ℕ}
    {x y : Fin (m + 1) × Fin r → R} (hx : x ∈ polytope lam μ α a b)
    (hy : y ∈ polytope lam' μ' α' a b) :
    x + y ∈ polytope (lam + lam') (μ + μ') (α + α') a b := by
  refine ⟨isPattern_add hx.1 hy.1, by rw [content_add, hx.2.1, hy.2.1], ?_⟩
  rw [flagBox_add]
  exact inBox_add hx.2.2 hy.2.2

/-- Flagged polytopes scale: `x ∈ P(λ/μ, α)` gives `n • x ∈ P(nλ/nμ, nα)`. -/
theorem nsmul_mem_polytope {lam μ : Fin r → R} {α : Fin m → R} {a b : Fin r → ℕ}
    {x : Fin (m + 1) × Fin r → R} (hx : x ∈ polytope lam μ α a b) (n : ℕ) :
    n • x ∈ polytope (n • lam) (n • μ) (n • α) a b := by
  refine ⟨isPattern_nsmul hx.1 n, by rw [content_nsmul, hx.2.1], ?_⟩
  rw [flagBox_nsmul]
  exact inBox_nsmul hx.2.2 n

end Polytope

end SkewGT
