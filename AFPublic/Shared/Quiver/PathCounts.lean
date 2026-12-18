/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Edge-label occurrence counts of actual paths

An actual finite path records a finitely supported natural count for every edge
label. Counts add under path concatenation. When edge weights factor through the
labels and take values in a commutative monoid, their product depends exactly on
these counts; repeated occurrences contribute the corresponding powers.
-/

@[expose] public section

noncomputable section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V] {ι : Type*}

/-- The finitely supported occurrence count of each edge label on an actual path. -/
def labelCounts (label : ∀ {a b : V}, (a ⟶ b) → ι) {a : V} :
    ∀ {b : V}, Path a b → ι →₀ ℕ
  | _, .nil => 0
  | _, .cons p e => labelCounts label p + Finsupp.single (label e) 1

/-- An empty path has no edge occurrences. -/
@[simp]
theorem labelCounts_nil (label : ∀ {a b : V}, (a ⟶ b) → ι) (a : V) :
    labelCounts label (Path.nil : Path a a) = 0 := rfl

/-- Appending an actual arrow adds one occurrence of its label. -/
@[simp]
theorem labelCounts_cons (label : ∀ {a b : V}, (a ⟶ b) → ι)
    {a b c : V} (p : Path a b) (e : b ⟶ c) :
    labelCounts label (p.cons e) = labelCounts label p + Finsupp.single (label e) 1 := rfl

/-- Concatenating actual paths adds their edge-label occurrence counts. -/
theorem labelCounts_comp (label : ∀ {a b : V}, (a ⟶ b) → ι)
    {a b c : V} (p : Path a b) (q : Path b c) :
    labelCounts label (p.comp q) = labelCounts label p + labelCounts label q := by
  induction q with
  | nil => simp
  | cons q e ih => simp only [Path.comp_cons, labelCounts_cons, ih, add_assoc]

/-- The original product of label-factorized weights equals the product indexed by counts. -/
theorem weight_eq_labelCounts_prod {K : Type*} [CommMonoid K]
    (label : ∀ {a b : V}, (a ⟶ b) → ι) (labelWeight : ι → K)
    (w : ∀ {a b : V}, (a ⟶ b) → K)
    (hw : ∀ {a b : V} (e : a ⟶ b), w e = labelWeight (label e))
    {a b : V} (p : Path a b) :
    p.weight w = (labelCounts label p).prod (fun i n ↦ labelWeight i ^ n) := by
  induction p with
  | nil => simp only [weight_nil, labelCounts_nil, Finsupp.prod_zero_index]
  | cons p e ih =>
      rw [weight_cons, labelCounts_cons,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i n ↦ labelWeight i ^ n) (pow_zero _),
        pow_one, ih, hw e]

end Quiver.Path
