/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ReducedIrreducible
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartJacobian
public import AFPublic.Shared.RingTheory.MvPolynomial.DivisorMultiplicity
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartBalanced

/-!
# Critical divisor of the marked projection

For `factors-eq-jacobian` and `factors-proposition-3` we work over
the full graph chart of a reduced pair. For a divisor lying over an
ambient divisor we express dominance by contraction of prime ideals.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {p : Pair}

open scoped Classical in
/-- The critical divisor on the graph chart is reduced and irreducible. -/
theorem irreducible_marked_jacobian (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    (e : RepVar (p.source + p.target) ≃ ChartVar p.source p.target) :
    Irreducible (polynomialJacobianMinor (chartPoly p.source p.target ℂ) e) := by
  obtain ⟨τ, hτ⟩ := detIrreducible_of_reduced hp hLR
  exact irreducible_chartJacobian τ e hτ

open scoped Classical in
/-- A repeated prime over a prime divisor is the critical prime, and its
multiplicity is exactly two. This does not count points of its generic fiber. -/
theorem marked_double_prime (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    {g : MvPolynomial (RepVar (p.source + p.target)) ℂ}
    {d : MvPolynomial (ChartVar p.source p.target) ℂ}
    (hg : Irreducible g) (hd : Irreducible d)
    (hc : ∀ q, d ∣ aeval (chartPoly p.source p.target ℂ) q → g ∣ q)
    (hr : d ^ 2 ∣ aeval (chartPoly p.source p.target ℂ) g) :
    (¬ d ^ 3 ∣ aeval (chartPoly p.source p.target ℂ) g) ∧
      ∀ e : RepVar (p.source + p.target) ≃ ChartVar p.source p.target,
        Associated d (polynomialJacobianMinor (chartPoly p.source p.target ℂ) e) := by
  classical
  obtain ⟨τ, _⟩ := detIrreducible_of_reduced hp hLR
  let e := (Fintype.equivOfCardEq (card_chartVar_eq τ)).symm
  refine ⟨not_cube_dvd_of_squarefree_jacobian e hg hd hc
    (irreducible_marked_jacobian hp hLR e).squarefree, fun l ↦ ?_⟩
  apply hd.associated_of_dvd (irreducible_marked_jacobian hp hLR l)
  simpa only [pow_one] using pow_dvd_jacobian_of_pow_succ_dvd l hg hd hc 1 hr

end StretchedLRFiniteness.Skeleton
