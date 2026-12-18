/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-! # Uniqueness of products under squarefreeness -/

public section

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R]
  [UniqueFactorizationMonoid R]

/-- The two cross products rule out every nonunit reduced factor in a nonzero
product relation. This is the algebraic rank-two-kernel lemma. -/
theorem associated_of_mul_eq_mul_of_squarefree_cross {p q s t : R}
    (hp : p ≠ 0) (hs : s ≠ 0) (hrel : p * s = q * t)
    (hpt : Squarefree (p * t)) (hqs : Squarefree (q * s)) :
    Associated p q ∧ Associated s t := by
  have hqt : q * t ≠ 0 := hrel ▸ mul_ne_zero hp hs
  have hq : q ≠ 0 := left_ne_zero_of_mul hqt
  have ht : t ≠ 0 := right_ne_zero_of_mul hqt
  obtain ⟨P, Q, h, hPQ, hP, hQ⟩ := exists_reduced_factors p hp q
  have hh : h ≠ 0 := by
    intro hz
    exact hp (by rw [← hP, hz, zero_mul])
  have hP0 : P ≠ 0 := by
    intro hz
    exact hp (by rw [← hP, hz, mul_zero])
  have hrel' : P * s = Q * t := by
    apply mul_left_cancel₀ hh
    simpa only [← mul_assoc, hP, hQ] using hrel
  have hPt : P ∣ t := hPQ.dvd_of_dvd_mul_left ⟨s, hrel'.symm⟩
  obtain ⟨v, hv⟩ := hPt
  have hsv : s = Q * v := by
    apply mul_left_cancel₀ hP0
    calc
      P * s = Q * t := hrel'
      _ = P * (Q * v) := by rw [hv]; ac_rfl
  have hPu : IsUnit P := hpt P ⟨h * v, by rw [← hP, hv]; ac_rfl⟩
  have hQu : IsUnit Q := hqs Q ⟨h * v, by rw [← hQ, hsv]; ac_rfl⟩
  constructor
  · rw [← hP, ← hQ]
    exact (associated_mul_unit_left _ _ hPu).trans
      (associated_mul_unit_left _ _ hQu).symm
  · rw [hsv, hv]
    exact (associated_unit_mul_left _ _ hQu).trans
      (associated_unit_mul_left _ _ hPu).symm

end UniqueFactorizationMonoid
