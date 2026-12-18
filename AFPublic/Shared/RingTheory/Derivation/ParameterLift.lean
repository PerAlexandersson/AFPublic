/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection
public import Mathlib.Algebra.Field.Subfield.Basic

/-! # Lifting expressions over the smaller coefficient field -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {K T E F : Type} [Field K] [Field T] [Field E] [Field F] [Algebra K E]
  [Algebra T F] [Algebra F E] {P : Subring E} {ρ : P →+* F} {U : Subalgebra K E}

/-- A linear combination over the moving coefficients lifts with a denominator
on the constant curve that does not vanish at the mark. -/
theorem parameter_lift [Algebra K F] {S : Set F} {A : Subalgebra K F}
    (hs : S ⊆ A) (hf : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x)
    {H : Subfield E} (hS : ∀ x ∈ S, algebraMap F E x ∈ H)
    (ht : ∀ a : T, ∃ y : P, (y : E) ∈ H ∧ ρ y = algebraMap T F a ∧
      ∃ d : P, (d : E) ∈ U ∧ ρ d ≠ 0 ∧ (↑(d * y) : E) ∈ U)
    (x : F) (hx : x ∈ Submodule.span T S) :
    ∃ y : P, (y : E) ∈ H ∧ ρ y = x ∧
      ∃ d : P, (d : E) ∈ U ∧ ρ d ≠ 0 ∧ (↑(d * y) : E) ∈ chart A U.toSubring := by
  let R := chart A U.toSubring
  have inc : U.toSubring ≤ R := fun _ h ↦ Subring.subset_closure (Or.inr h)
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, he⟩ := hf z
    refine ⟨y, by rw [hy]; exact hS z hz, he, 1, U.one_mem, (map_one ρ).trans_ne one_ne_zero, ?_⟩
    rw [one_mul, hy]
    exact Subring.subset_closure (Or.inl ⟨z, hs hz, rfl⟩)
  | zero =>
    exact ⟨0, H.zero_mem, map_zero ρ, 1, U.one_mem, (map_one ρ).trans_ne one_ne_zero,
      by rw [mul_zero]; exact R.zero_mem⟩
  | add z w _ _ h₁ h₂ =>
    obtain ⟨a, ha, ea, d, hd, nd, hda⟩ := h₁
    obtain ⟨b, hb, eb, e, he, ne, heb⟩ := h₂
    refine ⟨a + b, H.add_mem ha hb, by rw [map_add, ea, eb], d * e, U.mul_mem hd he,
      by rw [map_mul]; exact mul_ne_zero nd ne, ?_⟩
    rw [mul_add, mul_assoc d e b, mul_comm d e, mul_assoc e d a]
    exact R.add_mem (R.mul_mem (inc he) hda) (R.mul_mem (inc hd) heb)
  | smul a z _ h =>
    obtain ⟨b, hb, eb, e, he, ne, heb⟩ := h
    obtain ⟨u, hu, eu, d, hd, nd, hdu⟩ := ht a
    refine ⟨u * b, H.mul_mem hu hb, by rw [map_mul, eu, eb, Algebra.smul_def],
      d * e, U.mul_mem hd he, by rw [map_mul]; exact mul_ne_zero nd ne, ?_⟩
    rw [mul_mul_mul_comm d]
    exact R.mul_mem (inc hdu) heb

end ParameterCurve
