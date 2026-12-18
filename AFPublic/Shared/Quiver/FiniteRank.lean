/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Defs

/-!
# Finite path stars from local finiteness and decreasing rank

The vertex set need not be finite. Each path is either empty or consists of one
of finitely many actual outgoing arrows followed by a path of smaller rank.
-/

public section

namespace Quiver

universe u v

variable {V : Type u} [Quiver.{v} V] [∀ a : V, Finite (Star a)]

/-- A locally finite quiver with decreasing natural rank has finite path stars. -/
theorem finite_pathStar_of_rank_of_finite_stars (rank : V → ℕ)
    (hdecrease : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) (a : V) :
    Finite (PathStar a) := by
  classical
  suffices ∀ n : ℕ, ∀ a : V, rank a = n → Finite (PathStar a) from this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro a ha
      let (e : Star a) : Finite (PathStar e.1) :=
        ih (rank e.1) (ha ▸ hdecrease e.2) e.1 rfl
      let glue : PUnit.{1} ⊕ (Σ e : Star a, PathStar e.1) → PathStar a
        | .inl _ => ⟨a, Path.nil⟩
        | .inr ⟨e, b, p⟩ => ⟨b, e.2.toPath.comp p⟩
      apply Finite.of_surjective glue
      rintro ⟨b, p⟩
      cases p with
      | nil => exact ⟨.inl PUnit.unit, rfl⟩
      | @cons b c p e =>
          have hlen : (p.cons e).length ≠ 0 := by simp
          obtain ⟨d, f, q, hp, -⟩ := (p.cons e).length_ne_zero_iff_eq_comp.mp hlen
          refine ⟨.inr ⟨⟨d, f⟩, _, q⟩, ?_⟩
          change (⟨_, f.toPath.comp q⟩ : PathStar a) = ⟨_, p.cons e⟩
          rw [← hp]

/-- In particular, each pair of fixed endpoints has finitely many actual paths. -/
theorem finite_path_of_rank_of_finite_stars (rank : V → ℕ)
    (hdecrease : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) (a b : V) :
    Finite (Path a b) := by
  have := finite_pathStar_of_rank_of_finite_stars rank hdecrease a
  exact Finite.of_injective (fun p : Path a b ↦ (⟨b, p⟩ : PathStar a))
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)

end Quiver
