/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Gcd one from fixed-divisor instability -/

@[expose] public section

namespace Quiver.RepSpace.Reduction

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {a : Q → ℕ} {θ : Q → ℤ}

/-- The stable open meets the zero set of each irreducible polynomial. -/
def EveryPrimeHypersurfaceMeets (O : Set (CoordRep k Q a)) : Prop :=
  ∀ f : MvPolynomial (RepVar a) k, Irreducible f →
    ∃ A ∈ O, MvPolynomial.eval (arrowCoords a a k A) f = 0

/-- A semistable locus meeting every prime hypersurface rules out a common prime divisor. -/
theorem unitGcdOne_of_hypersurface_meets [IsAlgClosed k] [CharZero k]
    (hDS : DeterminantalSpanning k a) (hθ : semiInvariants k a θ ≠ ⊥)
    (O : Set (CoordRep k Q a)) (hO : ∀ A ∈ O, IsSemistable θ A)
    (hmeet : EveryPrimeHypersurfaceMeets O) :
    ∀ f : MvPolynomial (RepVar a) k, Irreducible f →
      ∃ s ∈ semiInvariants k a θ, ¬ f ∣ s := by
  intro f hf
  by_contra! hdiv
  obtain ⟨A, hAO, hzero⟩ := hmeet f hf
  exact not_isSemistable_of_dvd_semiInvariants hDS hθ hf hdiv A hzero (hO A hAO)

end Quiver.RepSpace.Reduction
