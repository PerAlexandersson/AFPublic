/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Codimensions of a pair of subspaces -/

namespace Submodule

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

/-- For two subspaces whose sum is the ambient subspace, the codimension
of their intersection is the sum of their codimensions. -/
public theorem finrank_pair_of_split (V A B : Submodule K W) [FiniteDimensional K V]
    (hA : A ≤ V) (hB : B ≤ V) (h : ∀ X ∈ V, ∃ P ∈ A, ∃ Q ∈ B, X = P + Q)
    {r s : ℕ} (hr : Module.finrank K A + r = Module.finrank K V)
    (hs : Module.finrank K B + s = Module.finrank K V) :
    Module.finrank K (A ⊓ B : Submodule K W) + r + s = Module.finrank K V := by
  have hsup : A ⊔ B = V := by
    refine le_antisymm (sup_le hA hB) ?_
    intro X hX
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := h X hX
    exact mem_sup.mpr ⟨P, hP, Q, hQ, hPQ.symm⟩
  let _ : FiniteDimensional K A := finiteDimensional_of_le hA
  let _ : FiniteDimensional K B := finiteDimensional_of_le hB
  have hd := finrank_sup_add_finrank_inf_eq A B
  rw [hsup] at hd
  lia

/-- A subspace of a finite-dimensional subspace has a finite codimension. -/
public theorem exists_finrank_complement {A V : Submodule K W} [FiniteDimensional K V]
    (hA : A ≤ V) : ∃ r : ℕ, Module.finrank K A + r = Module.finrank K V := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (finrank_mono hA)
  exact ⟨r, hr.symm⟩

end Submodule
