/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Transitivity from propagation along finitely many families -/

public section

namespace Submodule

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype I]

/-- At most one step per family is needed to attain every vector.
The subspaces of operators need only be increasing. -/
theorem transitive_of_propagation (E : ℕ → Submodule k (Module.End k V))
    (hmono : Monotone E) (W : I → Set V)
    (step : ∀ (x : V), x ≠ 0 → ∀ n : ℕ,
      let K := (E n).map (LinearMap.applyₗ (R := k) x)
      K ≠ ⊤ → ∃ i, ¬ W i ⊆ (K : Set V) ∧
        W i ⊆ ((E (n + 1)).map (LinearMap.applyₗ (R := k) x) : Set V))
    (x : V) (hx : x ≠ 0) (y : V) :
    ∃ T ∈ E (Fintype.card I), T x = y := by
  classical
  let K := fun n => (E n).map (LinearMap.applyₗ (R := k) x)
  have hK : Monotone K := fun _ _ h => map_mono (hmono h)
  let S := fun n => Finset.univ.filter fun i => W i ⊆ (K n : Set V)
  have hm : Monotone S := by
    intro m n h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz =>
      hK h ((Finset.mem_filter.mp hi).2 hz)⟩
  have hc (n : ℕ) (hn : K n ≠ ⊤) : n < (S (n + 1)).card := by
    induction n with
    | zero =>
      obtain ⟨i, _, hi⟩ := step x hx 0 hn
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    | succ n ih =>
      have h := ih (fun h => hn (top_unique (h ▸ hK (Nat.le_succ n))))
      obtain ⟨i, hbad, hi⟩ := step x hx (n + 1) hn
      have hlt : S (n + 1) ⊂ S (n + 2) := by
        refine ⟨hm (Nat.le_succ _), fun hle => hbad (Finset.mem_filter.mp (hle ?_)).2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact lt_of_le_of_lt h (Finset.card_lt_card hlt)
  have he : K (Fintype.card I) = ⊤ := by
    by_contra hn
    exact (hc _ hn).not_ge (Finset.card_le_univ _)
  exact (show y ∈ K (Fintype.card I) from he.symm ▸ mem_top)

end Submodule
