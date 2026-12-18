/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Choose

/-! # Splitting Laurent expressions on reciprocal charts -/

public section

namespace ParameterCurve

/-- A finite space of remainders modulo the parameter gives a uniform bound above which
every overlap element splits into sections on the two reciprocal charts. -/
theorem laurent_split {K T : Type} [Field K] [Field T] [Algebra K T] (t : T) (ht : t ≠ 0)
    (U V W : Subalgebra K T) (hu : U ≤ W) (hv : t⁻¹ ∈ V)
    (h₁ : ∀ z ∈ W, ∃ n : ℕ, t ^ n * z ∈ U)
    (h₂ : ∀ z ∈ W, ∃ n : ℕ, t⁻¹ ^ n * z ∈ V)
    (hs : ∃ s : Set T, s.Finite ∧ s ⊆ U ∧
      ∀ z ∈ U, ∃ a ∈ U, ∃ b ∈ Submodule.span K s, z = t * a + b) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ z ∈ W, ∃ a ∈ U, ∃ b ∈ V, z = a + t ^ m * b := by
  classical
  obtain ⟨s, hs, hsU, hrem⟩ := hs
  let : Fintype s := hs.fintype
  choose N hN using fun z : s ↦ h₂ z.val (hu (hsU z.property))
  let M := (Finset.univ : Finset s).sup N
  have hM (z : s) : N z ≤ M := Finset.le_sup (Finset.mem_univ z)
  have hlarge (n : ℕ) (hn : M ≤ n) (b : T) (hb : b ∈ Submodule.span K s) :
      t⁻¹ ^ n * b ∈ V := by
    induction hb using Submodule.span_induction with
    | mem z hz =>
      have hle : N ⟨z, hz⟩ ≤ n := (hM ⟨z, hz⟩).trans hn
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact V.mul_mem (V.pow_mem hv _) (hN ⟨z, hz⟩)
    | zero => rw [mul_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
    | smul c x _ hx => rw [Algebra.mul_smul_comm]; exact V.smul_mem hx c
  have hcancel (n : ℕ) : t ^ n * t⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  refine ⟨M, fun m hm z hz ↦ ?_⟩
  have hshift (r : ℕ) (b : T) : t ^ m * (t⁻¹ ^ (m + r) * b) = t⁻¹ ^ r * b := by
    rw [pow_add, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  have hsplit (n : ℕ) (u : T) (hu' : u ∈ U) :
      ∃ a ∈ U, ∃ b ∈ V, t⁻¹ ^ n * u = a + t ^ m * b := by
    induction n generalizing u with
    | zero =>
      exact ⟨u, hu', 0, V.zero_mem, by simp only [pow_zero, one_mul, mul_zero, add_zero]⟩
    | succ n ih =>
      obtain ⟨a, ha, b, hb, he⟩ := hrem u hu'
      obtain ⟨a', ha', b', hb', he'⟩ := ih a ha
      have hmem : t⁻¹ ^ (m + (n + 1)) * b ∈ V :=
        hlarge _ (hm.trans (Nat.le_add_right _ _)) b hb
      refine ⟨a', ha', b' + t⁻¹ ^ (m + (n + 1)) * b, V.add_mem hb' hmem, ?_⟩
      have hreduce : t⁻¹ ^ (n + 1) * (t * a) = t⁻¹ ^ n * a := by
        rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ ht]
      calc
        t⁻¹ ^ (n + 1) * u = t⁻¹ ^ n * a + t⁻¹ ^ (n + 1) * b := by rw [he, mul_add, hreduce]
        _ = _ := by rw [he', mul_add, hshift, add_assoc]
  obtain ⟨n, hn⟩ := h₁ z hz
  obtain ⟨a, ha, b, hb, h⟩ := hsplit n (t ^ n * z) hn
  refine ⟨a, ha, b, hb, ?_⟩
  rwa [← mul_assoc, mul_comm (t⁻¹ ^ n), hcancel, one_mul] at h

end ParameterCurve
