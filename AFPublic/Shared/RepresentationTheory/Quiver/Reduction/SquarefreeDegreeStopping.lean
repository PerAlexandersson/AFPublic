/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveDegreeStopping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import Mathlib.Tactic

/-!
# Squarefree stopping with the representation-theoretic inputs discharged

## Main declarations

* `squarefree_unit_sections_of_large_degree`: the complete unit-character space is
  squarefree once its gcd is one and the reciprocal degree exceeds the explicit bound.

Source: companion revision 6b849680, `reduction-squarefreeness-of-unit-sections`
and `reduction-theorem-2`. Stable decomposition, local numerical comparison, DW spanning,
and reciprocal Fulton are the already proved algebraic theorems.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- No source section has a repeated nonunit factor on the large reciprocal-degree branch. -/
theorem squarefree_unit_sections_of_large_degree {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a b : Q → ℕ) (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : AllPositivePairsHaveLRRealizations ℂ Q) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hnegative : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree b) :
    ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 → Squarefree s := by
  have hrecip : HasReciprocalLRSubpairRealizations a := by
    intro d he hHom
    obtain ⟨lam, mu, nu, _, hm⟩ := hLR a d he hHom
    exact ⟨lam, mu, nu, hm⟩
  have hnosq := no_squared_factor_of_large_degree_of_determinantalSpanning_acyclic hQ
    (fun d ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) d hQ)
    (fun d ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) d
      (isAcyclicBy_opposite hQ)) ha hgcd hstable hrecip
    (localQuiver_cycleDimension_le_lrDim_proved hQ) hsmall hnegative hlarge
  intro s hs hs0 f hf
  by_contra hnu
  exact hnosq s hs hs0 f hnu (by simpa only [pow_two] using hf)

end Quiver.RepSpace.Reduction
