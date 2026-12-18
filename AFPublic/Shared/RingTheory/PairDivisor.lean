/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# Common divisors of pairs independent modulo the square of a prime ideal

A common divisor in the prime ideal would give a relation forcing one
generator to belong to the square of the ideal.
-/

public section

namespace Ideal

/-- Independence modulo the square of a prime ideal forces both elements to be nonzero
and puts every common divisor outside the prime ideal. -/
theorem no_common_divisor_of_independent {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime]
    {f g : R} (hi : ∀ a b : R, a * f + b * g ∈ P ^ 2 → a ∈ P ∧ b ∈ P) :
    f ≠ 0 ∧ g ≠ 0 ∧ ∀ c : R, c ∣ f → c ∣ g → c ∉ P := by
  have hf : f ∉ P ^ 2 := by
    intro hf
    exact P.one_notMem ((hi 1 0 (by simpa only [one_mul, zero_mul, add_zero] using hf)).1)
  have hg : g ∉ P ^ 2 := by
    intro hg
    exact P.one_notMem ((hi 0 1 (by simpa only [zero_mul, one_mul, zero_add] using hg)).2)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hf (zero_mem _)
  · rintro rfl
    exact hg (zero_mem _)
  · rintro c ⟨d, rfl⟩ ⟨e, rfl⟩ hc
    have he : e * (c * d) + (-d) * (c * e) = 0 := by ring
    have hd : d ∈ P := P.neg_mem_iff.mp (hi e (-d) (he.symm ▸ zero_mem _)).2
    exact hf (by simpa only [pow_two] using Ideal.mul_mem_mul hc hd)

end Ideal
