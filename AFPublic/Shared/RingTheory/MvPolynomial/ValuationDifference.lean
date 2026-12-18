/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Normalizing polynomial differences in a valuation domain

A coordinate difference generating the ideal of all coordinate differences
also divides the difference of the two evaluations of every polynomial.
-/

public section

namespace MvPolynomial

/-- Distinct evaluations agreeing on coefficients have a difference quotient
that takes value one on some variable. -/
theorem exists_normalized_difference {k A σ : Type*} [Field k] [CommRing A] [IsDomain A]
    [Finite σ] (ht : ∀ a b : A, a ∣ b ∨ b ∣ a) (p q : MvPolynomial σ k →+* A)
    (hs : ∀ t, p (C t) = q (C t)) (hn : p ≠ q) :
    ∃ (δ : A) (Δ : MvPolynomial σ k → A), δ ≠ 0 ∧
      (∀ f, p f - q f = δ * Δ f) ∧ ∃ i, Δ (X i) = 1 := by
  classical
  let d (i : σ) := p (X i) - q (X i)
  have hne : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hn (ringHom_ext hs fun i ↦ sub_eq_zero.mp (h i))
  obtain ⟨i₀, hi₀⟩ := hne
  have hfinite (s : Finset σ) : ∃ i, d i ≠ 0 ∧ ∀ j ∈ s, d i ∣ d j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀, hi₀, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨i, hi, hdiv⟩ := ih
      rcases ht (d i) (d j) with hij | hji
      · refine ⟨i, hi, fun l hl ↦ ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hij
        · exact hdiv l hl
      · have hj' : d j ≠ 0 := fun h ↦ hi (zero_dvd_iff.mp (h ▸ hji))
        refine ⟨j, hj', fun l hl ↦ ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact dvd_rfl
        · exact hji.trans (hdiv l hl)
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨i, hi, hdiv⟩ := hfinite Finset.univ
  have hdvd (f : MvPolynomial σ k) : d i ∣ p f - q f := by
    induction f using MvPolynomial.induction_on with
    | C t => rw [hs, sub_self]; exact dvd_zero _
    | add f g hf hg =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hf hg
    | mul_X f j hf =>
      rw [map_mul, map_mul, show p f * p (X j) - q f * q (X j) =
        (p f - q f) * p (X j) + q f * (p (X j) - q (X j)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (hdiv j (Finset.mem_univ _)) _)
  choose Δ hΔ using hdvd
  refine ⟨d i, Δ, hi, hΔ, i, mul_left_cancel₀ hi ?_⟩
  rw [← hΔ (X i), mul_one]

end MvPolynomial
