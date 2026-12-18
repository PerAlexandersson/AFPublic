/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic

import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-! # Comparison of principal ideals in a Dedekind domain -/

public section

namespace Ideal

/-- The two principal ideal comparisons hold after multiplying by coefficients that sum to one. -/
theorem bezout_comparison {D : Type} [CommRing D] [IsDedekindDomain D]
    (x y : D) : ∃ a b c d : D, a + b = 1 ∧ a * y = c * x ∧ b * x = d * y := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, 1, 0, 0, by simp⟩
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr
    (le_sup_left : span ({x} : Set D) ≤ span {x} ⊔ span {y})
  have hmem : x ∈ span ({x} : Set D) * K ⊔ span {y} * K := by
    rw [← sup_mul, ← hK]
    exact mem_span_singleton_self x
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u, hu, rfl⟩ := mem_span_singleton_mul.mp hp
  obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.mp hq
  have hy (z : D) (hz : z ∈ K) : y * z ∈ span ({x} : Set D) := by
    rw [hK]
    exact mul_mem_mul (mem_sup_right (mem_span_singleton_self y)) hz
  obtain ⟨b, hb⟩ := mem_span_singleton'.mp (hy v hv)
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp (hy u hu)
  refine ⟨u, b, c, v, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hx
    calc
      (u + b) * x = x * u + y * v := by rw [add_mul, hb, mul_comm u x]
      _ = 1 * x := hpq.trans (one_mul _).symm
  · rw [hc, mul_comm]
  · rw [hb, mul_comm]

end Ideal
