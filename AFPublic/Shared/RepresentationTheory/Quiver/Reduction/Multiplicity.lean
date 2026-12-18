/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The multiplicity estimate in the repeated-factor reduction

## Main declarations

* `multiplicity_le_of_effective_segment`: `M ≤ k - k₀ + 1` from `reduction-lemma-1`.

Source: companion `reduction-theorem-2`. The starting complement `C` retains one
copy of the chosen summand; the remaining `M-1` copies form the effective segment.
-/

public section

namespace Quiver.RepSpace.Reduction

universe u v w

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {Q : Type v} [Quiver.{w} Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {a b C e : Q → ℕ} {M k₀ : ℕ}

/-- The companion's first inequality, with the precise effective-segment hypotheses. -/
theorem multiplicity_le_of_effective_segment {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning k a) (ha : ∀ i, 0 < a i)
    (hb : b = C + (M - 1) • e) (hC : C = 0 ∨ 0 < circ k a C)
    (he0 : e ≠ 0) (he : 0 < circ k a e) (hM : 2 ≤ M)
    (hgcd : ∀ p : MvPolynomial (RepVar a) k, Irreducible p →
      ∃ s ∈ semiInvariants k a (eulerWeightRight b), ¬ p ∣ s)
    (hstart : k₀ ≤ circ k a C) :
    (M : ℤ) ≤ (circ k a b : ℤ) - k₀ + 1 := by
  have h := le_circ_sub_circ_of_effective_segment hQ hDS ha hb hC he0 he hgcd
  lia

end Quiver.RepSpace.Reduction
