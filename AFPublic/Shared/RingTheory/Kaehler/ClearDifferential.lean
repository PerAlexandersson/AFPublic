/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-! # Clearing local denominators of one-forms -/

public section

namespace KaehlerDifferential

variable {C M : Type} [Field C] [Field M] [Algebra C M]

/-- A form regular over a localization admits a common denominator.
A differential of a fraction can require the square of its denominator. -/
theorem clear_differential (T V : Subalgebra C M)
    (hV : ∀ x ∈ V, ∃ s ∈ T, s ≠ 0 ∧ s⁻¹ ∈ V ∧ s * x ∈ T)
    (P : Submodule C (KaehlerDifferential C M))
    (hm : ∀ a ∈ T, ∀ ξ ∈ P, a • ξ ∈ P) (hd : ∀ a ∈ T, D C M a ∈ P)
    {ω : KaehlerDifferential C M} (hω : ω ∈ LinearMap.range (map C C V M)) :
    ∃ s ∈ T, s ≠ 0 ∧ s⁻¹ ∈ V ∧ s • ω ∈ P := by
  obtain ⟨η, rfl⟩ := hω
  have he : η ∈ Submodule.span V (Set.range (D C V)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem β hβ =>
    obtain ⟨b, rfl⟩ := hβ
    obtain ⟨s, hs, hne, hi, hsb⟩ := hV b b.property
    refine ⟨s * s, T.mul_mem hs hs, mul_ne_zero hne hne, ?_, ?_⟩
    · rw [mul_inv_rev]
      exact V.mul_mem hi hi
    rw [map_D]
    change (s * s) • D C M b.val ∈ P
    have hab := P.sub_mem (hm s hs _ (hd _ hsb)) (hm _ hsb _ (hd s hs))
    rwa [Derivation.leibniz, smul_add, ← mul_smul, ← mul_smul, add_sub_cancel_right] at hab
  | zero =>
    exact ⟨1, T.one_mem, one_ne_zero, by rw [inv_one]; exact V.one_mem,
      by rw [map_zero, smul_zero]; exact P.zero_mem⟩
  | add α β _ _ ha hb =>
    obtain ⟨s, hs, hne, hi, hα⟩ := ha
    obtain ⟨t, ht, hne', hi', hβ⟩ := hb
    refine ⟨s * t, T.mul_mem hs ht, mul_ne_zero hne hne', ?_, ?_⟩
    · rw [mul_inv_rev]
      exact V.mul_mem hi' hi
    rw [map_add, smul_add]
    refine P.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact hm _ ht _ hα
    · rw [mul_smul]
      exact hm _ hs _ hβ
  | smul b β _ hβ =>
    obtain ⟨s, hs, hne, hi, ht⟩ := hV b b.property
    obtain ⟨t, ht', hne', hi', hη⟩ := hβ
    refine ⟨s * t, T.mul_mem hs ht', mul_ne_zero hne hne', ?_, ?_⟩
    · rw [mul_inv_rev]
      exact V.mul_mem hi' hi
    rw [map_smul]
    change (s * t) • (b.val • map C C V M β) ∈ P
    rw [← mul_smul, mul_right_comm, mul_smul]
    exact hm _ ht _ hη

end KaehlerDifferential
