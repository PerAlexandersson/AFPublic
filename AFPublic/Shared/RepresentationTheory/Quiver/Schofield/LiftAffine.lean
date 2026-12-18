/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftBoundary
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.Abel

/-! # Affine closure of cleared lifts -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
/-- A numerator has local lifts and satisfies the cleared presentation equation. -/
@[expose] def IsClearedLift (a : Q → ℕ) {b : Q → ℕ}
    (A J V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ))
    (d : MvPolynomial (RepVar b) ℂ) : Prop :=
  LocallyDivisibleLift a A V d ∧ ∃ W, d • J + V * A = A * W

open Classical in
private def locallyDivisibleSpace (A : PMat) (d : Poly) : Submodule ℂ PMat where
  carrier := {V | LocallyDivisibleLift a A V d}
  zero_mem' := by
    intro W hW
    exact ⟨1, by simp, 0, 0, by simp⟩
  add_mem' := by
    intro X Y hX hY W hW
    obtain ⟨u, hu, S, T, he⟩ := hX W hW
    obtain ⟨v, hv, P, R, hf⟩ := hY W hW
    refine ⟨u * v, by rw [map_mul]; exact mul_ne_zero hu hv,
      v • S + u • P, v • T + u • R, ?_⟩
    calc
      (u * v) • (X + Y) = v • (u • X) + u • (v • Y) := by
        rw [smul_add, smul_smul, smul_smul, mul_comm v u]
      _ = A * (v • S + u • P) + d • (v • T + u • R) := by
        simp only [he, hf, smul_add, Matrix.mul_add, Matrix.mul_smul, smul_smul,
          mul_comm v d, mul_comm u d]
        abel
  smul_mem' := by
    intro c X hX W hW
    obtain ⟨u, hu, S, T, he⟩ := hX W hW
    refine ⟨u, hu, c • S, c • T, ?_⟩
    calc
      u • (c • X) = c • (u • X) := smul_comm _ _ _
      _ = A * (c • S) + d • (c • T) := by
        rw [he, smul_add, Matrix.mul_smul, smul_comm c d]

open Classical in
/-- Adding an element of the span of differences between cleared lifts preserves the lift. -/
theorem IsClearedLift.of_sub_mem_span {I : Type*} {A J V Z : PMat} {d : Poly}
    (hV : IsClearedLift a A J V d) (T : I → PMat)
    (hT : ∀ i, IsClearedLift a A J (T i) d)
    (hZ : Z - V ∈ Submodule.span ℂ (Set.range fun i => T i - V)) :
    IsClearedLift a A J Z d := by
  let S := locallyDivisibleSpace A d
  have hspan : Submodule.span ℂ (Set.range fun i => T i - V) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact S.sub_mem (hT i).1 hV.1
  refine ⟨?_, ?_⟩
  · have hz : Z ∈ S := by simpa only [sub_add_cancel] using S.add_mem (hspan hZ) hV.1
    exact hz
  · obtain ⟨W, hW⟩ := hV.2
    let B := (LinearMap.range (LinearMap.mulLeft ℂ A)).comap (LinearMap.mulRight ℂ A)
    have hspan' : Submodule.span ℂ (Set.range fun i => T i - V) ≤ B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨U, hU⟩ := (hT i).2
      refine ⟨U - W, ?_⟩
      change A * (U - W) = (T i - V) * A
      rw [Matrix.mul_sub, ← hU, ← hW, add_sub_add_left_eq_sub, Matrix.sub_mul]
    obtain ⟨U, hU⟩ := hspan' hZ
    change A * U = (Z - V) * A at hU
    refine ⟨W + U, ?_⟩
    rw [Matrix.mul_add, hU, ← hW, Matrix.sub_mul]
    abel

end Quiver.RepSpace
