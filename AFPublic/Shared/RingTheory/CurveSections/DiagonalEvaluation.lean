/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
import Mathlib.Tactic.Ring

/-! # A single dual coordinate at a marked point -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {G : LineFrame E} {U : Subalgebra K E}

/-- At least one diagonal pairing has nonzero value at the mark. -/
theorem diagonal_evaluation (p : U →ₐ[K] K) (g : G.Compatible G U.toSubring) :
    ∃ i, p ⟨_, g.1 i i⟩ ≠ 0 := by
  let d (i : Fin G.n) : U := ⟨G.z i * G.w i, g.1 i i⟩
  have hd : ∑ i, d i = 1 := by
    apply Subtype.ext
    change U.val (∑ i, d i) = U.val 1
    rw [map_sum, map_one]
    change (∑ i, G.z i * G.w i) = 1
    simpa only [mul_comm] using G.unit
  have hs : ∑ i, p (d i) = 1 := by rw [← map_sum, hd, map_one]
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact ⟨i, hi⟩

/-- A diagonal pairing with nonzero marked value detects vanishing in all dual
coordinates. -/
theorem diagonal_vanish (p : U →ₐ[K] K) (g : G.Compatible G U.toSubring)
    (i : Fin G.n) (hi : p ⟨_, g.1 i i⟩ ≠ 0) {x : E} (hx : ∀ j, G.z j * x ∈ U) :
    p ⟨_, hx i⟩ = 0 ↔ ∀ j, p ⟨_, hx j⟩ = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ h i⟩
  have he : (⟨_, g.1 i i⟩ : U) * ⟨_, hx j⟩ = (⟨_, g.1 j i⟩ : U) * ⟨_, hx i⟩ := by
    apply Subtype.ext
    change (G.z i * G.w i) * (G.z j * x) = (G.z j * G.w i) * (G.z i * x)
    ring
  have hp := congrArg p he
  rw [map_mul, map_mul, h, mul_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left hi

end Derivation.LineFrame
