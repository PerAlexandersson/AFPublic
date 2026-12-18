/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.IndependentBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Finite.Sigma

/-! # Simultaneous interpolation from local derivative rows -/

public section

namespace Derivation

variable {k K J : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Finite J]
  {d : ℕ} {N : J → ℕ}

/-- If a common zero forces a linear row test of all the velocities, one tuple of evaluations
separates the sections on every curve. -/
theorem simultaneous_rows
    (x : Fin (d + 1) → (i : J) → Fin (N i) → K)
    (hx : AlgebraicIndependent k
      (fun p : Σ _ : Fin (d + 1), Σ i, Fin (N i) ↦ x p.1 p.2.1 p.2.2))
    (β : Derivation k K K →ₗ[K] (Fin d → K))
    (φ : Fin (d + 1) → (i : J) → (Fin (N i) → K) →ₗ[K] (Fin (N i) → K))
    (h : ∀ a i (v : Fin (N i) → K), v ≠ 0 → φ a i v = 0 →
      ∃ q : (Fin (N i) → K) →ₗ[K] (Fin (N i) → K), q v = 0 ∧
        ∀ D : Derivation k K K, β D = 0 → ∃ w, ∀ j, q w j = D (x a i j)) :
    ∃ a, ∀ i (v : Fin (N i) → K), φ a i v = 0 → v = 0 := by
  classical
  let T := Σ i, Fin (N i)
  let y (a : Fin (d + 1)) (p : T) := x a p.1 p.2
  obtain ⟨a, ha⟩ := independent_blocks (ι := fun _ ↦ T) y hx β
  refine ⟨a, fun i v hv ↦ ?_⟩
  by_contra hn
  obtain ⟨q, hq, hrows⟩ := h a i v hn hv
  let f (j : Fin (N i)) : T := ⟨i, j⟩
  have hf : Function.Injective f := by
    intro j l e
    exact eq_of_heq (Sigma.mk.inj e).2
  have hsurj : Function.Surjective q := by
    intro u
    obtain ⟨D, hd, he⟩ := ha (Function.extend f u 0)
    obtain ⟨w, hw⟩ := hrows D hd
    exact ⟨w, funext fun j ↦ (hw j).trans ((he (f j)).trans (hf.extend_apply _ _ _))⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q) rfl).mpr hsurj
  exact hn (hi (hq.trans q.map_zero.symm))

end Derivation
