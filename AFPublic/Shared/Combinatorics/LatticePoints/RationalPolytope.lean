/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Rational polytopes

A *rational polytope* in `ℚ^M` is a bounded set `{x : A x ≤ b}` cut out by finitely many
inequalities with integral data `A : Matrix (Fin m) M ℤ`, `b : Fin m → ℤ` (rational data can be
scaled to integral data). Polytopes need not be lattice polytopes: flagged Kostka polytopes are
rational (`docs/FlaggedSkewKostka/MODULES.md`, decision "Polytopes over ℚ").

## Main declarations

* `RationalPolytope.polyhedron A b`: the set `{x : ∑ j, A r j * x j ≤ b r for all r}`.
* `RationalPolytope M`: integral data with a bounded polyhedron; `RationalPolytope.toSet`.
* `RationalPolytope.convex_toSet`, `RationalPolytope.exists_abs_le`.
* `RationalPolytope.translate`: translation by an integer vector, `toSet_translate`.
* `RationalPolytope.ofFintype`: a bounded system of integral inequalities indexed by any finite
  type, with `mem_toSet_ofFintype`; `RationalPolytope.linForm`.
-/

@[expose] public section

variable {M : Type*} [Fintype M]

/-- A bounded rational polyhedron `{x ∈ ℚ^M : A x ≤ b}` with integral data. -/
structure RationalPolytope (M : Type*) [Fintype M] where
  /-- The number of inequalities. -/
  m : ℕ
  /-- The integral matrix of the inequalities. -/
  A : Fin m → M → ℤ
  /-- The integral right-hand sides. -/
  b : Fin m → ℤ
  /-- The polyhedron is bounded. -/
  bounded : ∃ B : ℚ, ∀ x : M → ℚ, (∀ r, ∑ j, (A r j : ℚ) * x j ≤ b r) → ∀ j, |x j| ≤ B

namespace RationalPolytope

/-- The polyhedron `{x : ∑ j, A r j * x j ≤ b r for all r}`. -/
def polyhedron {m : ℕ} (A : Fin m → M → ℤ) (b : Fin m → ℤ) : Set (M → ℚ) :=
  {x | ∀ r, ∑ j, (A r j : ℚ) * x j ≤ b r}

theorem convex_polyhedron {m : ℕ} (A : Fin m → M → ℤ) (b : Fin m → ℤ) :
    Convex ℚ (polyhedron A b) := by
  intro x hx y hy s t hs ht hst r
  have h₁ := hx r
  have h₂ := hy r
  calc ∑ j, (A r j : ℚ) * (s • x + t • y) j
      = s * ∑ j, (A r j : ℚ) * x j + t * ∑ j, (A r j : ℚ) * y j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ←
          Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ s * b r + t * b r := by gcongr
    _ = b r := by rw [← add_mul, hst, one_mul]

/-- The points of a rational polytope. -/
def toSet (P : RationalPolytope M) : Set (M → ℚ) := polyhedron P.A P.b

theorem mem_toSet {P : RationalPolytope M} {x : M → ℚ} :
    x ∈ P.toSet ↔ ∀ r, ∑ j, (P.A r j : ℚ) * x j ≤ P.b r := Iff.rfl

theorem convex_toSet (P : RationalPolytope M) : Convex ℚ P.toSet := convex_polyhedron _ _

/-- A rational polytope lies in a box `[-B, B]^M` with `B` a natural number. -/
theorem exists_abs_le (P : RationalPolytope M) :
    ∃ B : ℕ, ∀ x ∈ P.toSet, ∀ j, |x j| ≤ B := by
  obtain ⟨B, hB⟩ := P.bounded
  exact ⟨⌈B⌉₊, fun x hx j ↦ (hB x hx j).trans (Nat.le_ceil B)⟩

/-- The translate `P + v` of a rational polytope by an integer vector: `A x ≤ b + A v`. -/
def translate (P : RationalPolytope M) (v : M → ℤ) : RationalPolytope M where
  m := P.m
  A := P.A
  b r := P.b r + ∑ j, P.A r j * v j
  bounded := by
    obtain ⟨B, hB⟩ := P.bounded
    refine ⟨B + ∑ j, |(v j : ℚ)|, fun x hx j ↦ ?_⟩
    have h := hB (fun j ↦ x j - v j) (fun r ↦ by
      have := hx r
      push_cast at this
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith) j
    have hv : |(v j : ℚ)| ≤ ∑ j, |(v j : ℚ)| :=
      Finset.single_le_sum (f := fun j ↦ |(v j : ℚ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    calc |x j| = |(x j - v j) + v j| := by ring_nf
      _ ≤ |x j - v j| + |(v j : ℚ)| := abs_add_le _ _
      _ ≤ B + ∑ j, |(v j : ℚ)| := add_le_add h hv

theorem toSet_translate (P : RationalPolytope M) (v : M → ℤ) :
    (P.translate v).toSet = (fun x ↦ x + fun j ↦ (v j : ℚ)) '' P.toSet := by
  ext x
  simp only [mem_toSet, translate, Set.mem_image]
  constructor
  · intro hx
    refine ⟨fun j ↦ x j - v j, fun r ↦ ?_, by ext j; simp⟩
    have := hx r
    push_cast at this
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  · rintro ⟨y, hy, rfl⟩ r
    have := hy r
    push_cast
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith

/-- The integral linear form `v ↦ ∑ j, v j * x j` evaluated at a rational point `x`. -/
def linForm (x : M → ℚ) : (M → ℤ) →+ ℚ where
  toFun v := ∑ j, (v j : ℚ) * x j
  map_zero' := by simp
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]

theorem linForm_apply (x : M → ℚ) (v : M → ℤ) : linForm x v = ∑ j, (v j : ℚ) * x j := rfl

theorem linForm_single [DecidableEq M] (x : M → ℚ) (γ : M) :
    linForm x (Pi.single γ 1) = x γ := by
  simp [linForm_apply, Pi.single_apply]

/-- A bounded system of integral inequalities `∑ j, A i j * x j ≤ b i`, indexed by a finite
type `ι`, is a rational polytope. -/
noncomputable def ofFintype {ι : Type*} [Fintype ι] (A : ι → M → ℤ) (b : ι → ℤ)
    (hb : ∃ B : ℚ, ∀ x : M → ℚ, (∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i) → ∀ j, |x j| ≤ B) :
    RationalPolytope M where
  m := Fintype.card ι
  A k := A ((Fintype.equivFin ι).symm k)
  b k := b ((Fintype.equivFin ι).symm k)
  bounded := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun x hx => hB x fun i => by simpa using hx (Fintype.equivFin ι i)⟩

theorem mem_toSet_ofFintype {ι : Type*} [Fintype ι] {A : ι → M → ℤ} {b : ι → ℤ}
    {hb : ∃ B : ℚ, ∀ x : M → ℚ, (∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i) → ∀ j, |x j| ≤ B}
    {x : M → ℚ} : x ∈ (ofFintype A b hb).toSet ↔ ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  rw [mem_toSet]
  refine ⟨fun hx i => ?_, fun hx k => hx _⟩
  simpa [ofFintype] using hx (Fintype.equivFin ι i)

end RationalPolytope

end
