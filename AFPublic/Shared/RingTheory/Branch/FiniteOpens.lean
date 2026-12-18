/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Defs

/-! # Finite selection of principal opens -/

public section

/-- A finite subfamily of the given principal opens has the same union. -/
theorem Ideal.finite_opens {A : Type} [CommRing A] [IsNoetherianRing A] (S : Set A) :
    ∃ s : Finset A, ↑s ⊆ S ∧ ∀ q : Ideal A, (∃ t ∈ S, t ∉ q) → ∃ t ∈ s, t ∉ q := by
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) S).mp
    (isNoetherian_def.mp (inferInstance : IsNoetherian A A) _)
  refine ⟨s, hs, fun q ⟨t, ht, hq⟩ ↦ ?_⟩
  by_contra h
  have hle : Submodule.span A S ≤ q := by
    rw [he]
    exact Submodule.span_le.mpr fun x hx ↦ by
      by_contra hn
      exact h ⟨x, hx, hn⟩
  exact hq (hle (Submodule.subset_span ht))
