/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourcePairing
import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.Shared.RingTheory.MvPolynomial.MixedIncidence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Radicality of the generic source incidence -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- Radicality for any nonzero square universal determinant, including
the case of a reducible determinant with repeated pure factors. -/
theorem genericSourceIdeal_isRadical_of_ne_zero (τ : AIdx a b ≃ VIdx a b)
    (hn : determinantPolynomial τ ≠ 0) : (genericSourceIdeal τ).IsRadical := by
  apply MvPolynomial.genericIncidence_isRadical_of_mixed _ hn
  intro f hf hs ht h
  exact mixedPrimeSimple_of_determinant_ne_zero τ hn hf ⟨hs, ht⟩
    ((dvd_mul_right f f).trans h) h

/-- A nonempty chart certifies the required nonvanishing. -/
theorem genericSourceIdeal_isRadical_of_chart (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep ℂ Q.Vertex a) (hu : targetDeterminant τ U ≠ 0) :
    (genericSourceIdeal τ).IsRadical := by
  apply genericSourceIdeal_isRadical_of_ne_zero
  intro hz
  apply hu
  rw [← specializeRight_flip_determinantPolynomial τ U, hz, map_zero, map_zero]

end StretchedLRFiniteness.Skeleton
