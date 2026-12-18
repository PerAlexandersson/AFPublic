/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A basis dichotomy for a finite rank threshold -/

public section

namespace Submodule

/-- A subspace either contains an independent family of the prescribed size or has a basis
of strictly smaller size. -/
theorem independent_or_small_basis {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (n : ℕ) :
    (∃ w : Fin n → V, LinearIndependent K w ∧ ∀ i, w i ∈ W) ∨
      ∃ d : ℕ, d < n ∧ Nonempty (Module.Basis (Fin d) K W) := by
  by_cases hn : (n : Cardinal) ≤ Module.rank K W
  · obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank hn
    exact Or.inl ⟨fun i ↦ (w i : V), hw.map' W.subtype W.ker_subtype,
      fun i ↦ (w i).property⟩
  · have hlt : Module.rank K W < (n : Cardinal) := lt_of_not_ge hn
    let : Module.Finite K W :=
      Module.rank_lt_aleph0_iff.mp (hlt.trans Cardinal.natCast_lt_aleph0)
    exact Or.inr ⟨Module.finrank K W, FiniteDimensional.finrank_lt_iff_rank_lt.mpr hlt,
      ⟨Module.finBasis K W⟩⟩

end Submodule
