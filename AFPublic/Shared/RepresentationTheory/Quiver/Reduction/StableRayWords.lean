/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic

/-! # Words span their generated algebra -/

public section

noncomputable section

namespace Algebra

open Module Submodule

/-- Words in the generators span their generated algebra, including the empty word. -/
theorem span_words_eq_adjoin {k A J : Type*} [Field k] [Ring A] [Algebra k A]
    (X : J → A) :
    Submodule.span k (Set.range fun w : List J ↦ (w.map X).prod) =
      (Algebra.adjoin k (Set.range X)).toSubmodule := by
  have h : (Submonoid.closure (Set.range X) : Set A) =
      Set.range (fun w : List J ↦ (w.map X).prod) := by
    ext a
    constructor
    · intro ha
      induction ha using Submonoid.closure_induction with
      | mem a ha => obtain ⟨j, rfl⟩ := ha; exact ⟨[j], by simp⟩
      | one => exact ⟨[], by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨v, rfl⟩ := ha
        obtain ⟨w, rfl⟩ := hb
        exact ⟨v ++ w, by simp⟩
    · rintro ⟨w, rfl⟩
      induction w with
      | nil => simp
      | cons j w ih =>
        simpa using (Submonoid.closure (Set.range X)).mul_mem
          (Submonoid.subset_closure ⟨j, rfl⟩) ih
  rw [Algebra.adjoin_eq_span, h]

end Algebra
