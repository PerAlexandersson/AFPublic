/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RepresentationTheory.Quiver.FirstArrow
import Mathlib.Tactic

/-!
# First-arrow induction for actual directed paths

## Main declarations

* `eq_prepend_of_first`
* `path_prepend_induction`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
Reuses `TauCeti/RepresentationTheory/Quiver/FirstArrow.lean` at commit d91980bd.
All previously committed Spanning modules remain frozen.
-/

public section

namespace Quiver.RepSpace.Spanning

variable {Q : Type*} [Quiver Q] {v : Q}

/-- The nontrivial branch of the upstream first-arrow equivalence is the actual concatenation. -/
theorem eq_prepend_of_first {x y : Q} (p : Path x v) (e : x ⟶ y) (q : Path y v)
    (h : TauCeti.pathFirstArrowEquiv x v p = Sum.inr ⟨y, e, q⟩) :
    p = e.toPath.comp q := by
  apply (TauCeti.pathFirstArrowEquiv x v).injective
  rw [h, TauCeti.pathFirstArrowEquiv_toPath_comp]

/-- First-arrow induction, decreasing the length of the actual remaining directed path. -/
theorem path_prepend_induction {C : ∀ x : Q, Path x v → Prop}
    (hnil : C v Path.nil)
    (hstep : ∀ (x y : Q) (e : x ⟶ y) (p : Path y v), C y p → C x (e.toPath.comp p))
    (x : Q) (p : Path x v) : C x p := by
  have aux (n : ℕ) : ∀ (x : Q) (p : Path x v), p.length = n → C x p := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x p hlen
      cases he : TauCeti.pathFirstArrowEquiv x v p with
      | inl hx =>
        obtain ⟨hx⟩ := hx
        subst x
        have hp : p = Path.nil := (TauCeti.pathFirstArrowEquiv v v).injective
          (he.trans (TauCeti.pathFirstArrowEquiv_nil v).symm)
        rw [hp]
        exact hnil
      | inr z =>
        rcases z with ⟨y, e, q⟩
        have hp := eq_prepend_of_first p e q he
        rw [hp] at hlen ⊢
        apply hstep x y e q
        apply ih q.length ?_ y q rfl
        rw [Path.length_comp, Path.length_toPath] at hlen
        lia
  exact aux p.length x p rfl

end Quiver.RepSpace.Spanning
