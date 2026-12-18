/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CanonicalFinitePair
public import AFPublic.StretchedLRFiniteness.Skeleton.FreshAlgebraicModelReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalExceptionalStep
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The numerical omitted-boundary branch as an actual paper pair -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

@[expose] def paperQuiverOfPerpendicular (Q : PerpendicularQuiver) : FiniteAcyclicQuiver where
  Vertex := Q.Vertex
  quiver := Q.quiver
  vertices := Q.vertices
  arrows := Q.arrows
  height := Q.height
  increasing := Q.increasing

private def NumericalBoundaryPairStep (p : Pair) : Prop :=
    ∀ (_M : FreshReductionState p), (∀ i, 0 < p.target i) →
      IsPrimitiveDimension p.target →
      ∀ C : NumericalEulerCharacter (k := ℂ) p.source p.target,
      ∀ f : MvPolynomial (RepVar p.target) ℂ, Irreducible f →
        (∀ B : CoordRep ℂ p.quiver.Vertex p.target, IsSemistable C.character B →
          MvPolynomial.eval (arrowCoords p.target p.target ℂ B) f ≠ 0) →
        ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
          p.sourceDegree ≤ q.sourceDegree ∧ q.targetDegree = p.targetDegree ∧
          Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex ∧
          (∀ m, EulerLevelCover ℂ p.source p.target m → EulerLevelCover ℂ q.source q.target m)

private theorem numerical_boundary_step_canonical (p : Pair) :
    NumericalBoundaryPairStep (canonicalFinitePair p) := by
  let p₀ := canonicalFinitePair p
  intro M hb hprim C f hf hmiss
  have hOld := (pair_isStableNegative_iff_shared p₀).mp M.stable_negative
  obtain ⟨e, L, a', b', _, hc, hstable, _, _, hs, ht, _, hcard, hLR, hcov⟩ :=
    C.exists_numerical_step_of_boundary p₀.quiver.increasing hb hOld hprim
      M.all_positive_lr hf hmiss
  let q : Pair := ⟨paperQuiverOfPerpendicular L.reduced, a', b'⟩
  have hq : q.IsStableNegative := (pair_isStableNegative_iff_shared q).mpr hstable
  exact ⟨q, ⟨hq, hLR⟩, hc, hs, ht, hcard, hcov⟩

/-- Projection keeps the target degree and every covering level. -/
theorem exists_smaller_pair_with_cover_of_numerical_boundary (p : Pair) :
    ∀ (_M : FreshReductionState p), (∀ i, 0 < p.target i) →
      IsPrimitiveDimension p.target →
      ∀ C : NumericalEulerCharacter (k := ℂ) p.source p.target,
      ∀ f : MvPolynomial (RepVar p.target) ℂ, Irreducible f →
        (∀ B : CoordRep ℂ p.quiver.Vertex p.target, IsSemistable C.character B →
          MvPolynomial.eval (arrowCoords p.target p.target ℂ B) f ≠ 0) →
        ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
          p.sourceDegree ≤ q.sourceDegree ∧ q.targetDegree = p.targetDegree ∧
          Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex ∧
          (∀ m, EulerLevelCover ℂ p.source p.target m → EulerLevelCover ℂ q.source q.target m) := by
  exact (congrArg NumericalBoundaryPairStep (canonicalFinitePair_eq p)).mp
    (numerical_boundary_step_canonical p)

/-- The actual new pair has the same coefficient, nondecreasing degrees and fewer vertices. -/
theorem exists_smaller_pair_of_numerical_boundary (p : Pair) :
    ∀ (_M : FreshReductionState p), (∀ i, 0 < p.target i) →
      IsPrimitiveDimension p.target →
      ∀ C : NumericalEulerCharacter (k := ℂ) p.source p.target,
      ∀ f : MvPolynomial (RepVar p.target) ℂ, Irreducible f →
        (∀ B : CoordRep ℂ p.quiver.Vertex p.target, IsSemistable C.character B →
          MvPolynomial.eval (arrowCoords p.target p.target ℂ B) f ≠ 0) →
        ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
          p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
          Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex := by
  intro M hb hprim C f hf hmiss
  obtain ⟨q, hq, hc, hs, ht, hcard, _⟩ :=
    exists_smaller_pair_with_cover_of_numerical_boundary p M hb hprim C f hf hmiss
  exact ⟨q, hq, hc, hs, ht.ge, hcard⟩

end StretchedLRFiniteness.Skeleton
