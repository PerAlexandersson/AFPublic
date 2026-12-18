/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.EuclideanDomain

/-! # Reduced fractions in a singly generated transcendental extension -/

public section

namespace Derivation

open Polynomial

/-- An element of a rational function field is either polynomial in the transcendental
parameter or represented by a coprime fraction with a nonunit denominator. -/
theorem reduced_fraction {k K : Type} [Field k] [Field K] [Algebra k K] {t r : K}
    (ht : Transcendental k t) (hr : r ∈ IntermediateField.adjoin k ({t} : Set K)) :
    (∃ p : k[X], r = aeval t p) ∨
      ∃ p q : k[X], IsCoprime p q ∧ q ≠ 0 ∧ ¬ IsUnit q ∧ r = aeval t p / aeval t q := by
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff k r).mp hr
  by_cases hq : q = 0
  · left
    exact ⟨0, by simpa [hq] using he⟩
  have heval {u : k[X]} (hu : u ≠ 0) : aeval t u ≠ 0 :=
    fun h ↦ hu ((transcendental_iff.mp ht) u h)
  classical
  let : GCDMonoid k[X] := EuclideanDomain.gcdMonoid _
  let g := GCDMonoid.gcd p q
  let p' := p / g
  let q' := q / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  have hp' : g * p' = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have hq' : g * q' = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  have hne : q' ≠ 0 := right_div_gcd_ne_zero (p := p) hq
  have hred : r = aeval t p' / aeval t q' := by
    calc
      r = aeval t (g * p') / aeval t (g * q') := by rw [hp', hq', he]
      _ = aeval t p' / aeval t q' := by rw [map_mul, map_mul, mul_div_mul_left _ _ (heval hg)]
  by_cases hunit : IsUnit q'
  · obtain ⟨b, hb⟩ := isUnit_iff_dvd_one.mp hunit
    left
    refine ⟨p' * b, hred.trans ?_⟩
    symm
    apply (eq_div_iff (heval hne)).mpr
    rw [map_mul, mul_assoc, mul_comm (aeval t b) (aeval t q'), ← map_mul, ← hb,
      map_one, mul_one]
  · exact Or.inr ⟨p', q', isCoprime_div_gcd_div_gcd hq, hne, hunit, hred⟩

end Derivation
