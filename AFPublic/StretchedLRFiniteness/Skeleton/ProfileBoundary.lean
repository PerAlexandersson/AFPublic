/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalBoundaryPairStep
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
public import AFPublic.StretchedLRFiniteness.Skeleton.FreshSupportDeletion
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DeleteProfileCovers
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeProfileCovers
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Keeping all ray covers during a numerical projection

In `models-proposition-1` the new Euler character may differ from
the one used to find the omitted divisor. The property below allows
the covering level to depend on the new ray's Hilbert function.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

/-- Every covering statement indexed by a class of Hilbert functions descends. -/
@[expose] def PreservesProfiles (p q : Pair) : Prop :=
  ∀ R m, EulerProfileCovers ℂ p.quiver.Vertex R m → EulerProfileCovers ℂ q.quiver.Vertex R m

theorem PreservesProfiles.trans {p q r : Pair} (h : PreservesProfiles p q)
    (g : PreservesProfiles q r) : PreservesProfiles p r :=
  fun R m hR => g R m (h R m hR)

theorem preservesProfiles_reciprocal (p : Pair) : PreservesProfiles p (reciprocalPair p) :=
  fun _ _ h => h.opposite

theorem preservesProfiles_delete (p : Pair) (v : p.quiver.Vertex) :
    PreservesProfiles p (deletePair p v) := by
  classical
  exact fun _ _ h => h.deleteVertex v

private def BoundaryStep (p : Pair) : Prop :=
  FreshReductionState p → Sincere p.target → PrimitiveDimension p.target →
    ∀ C : NumericalEulerCharacter (k := ℂ) p.source p.target,
    ∀ f : MvPolynomial (RepVar p.target) ℂ, Irreducible f →
      (∀ B : CoordRep ℂ p.quiver.Vertex p.target, IsSemistable C.character B →
        MvPolynomial.eval (arrowCoords p.target p.target ℂ B) f ≠ 0) →
      ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
        p.sourceDegree ≤ q.sourceDegree ∧ q.targetDegree = p.targetDegree ∧
        Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex ∧ PreservesProfiles p q

set_option backward.isDefEq.respectTransparency.types false in
private theorem canonical_step (p : Pair) : BoundaryStep (canonicalFinitePair p) := by
  intro M hb hprim C f hf hmiss
  let p₀ := canonicalFinitePair p
  have hOld := (pair_isStableNegative_iff_shared p₀).mp M.stable_negative
  obtain ⟨e, L, a, b, _, hc, hstable, _, _, hs, ht, _, hcard, hLR, _, hprof⟩ :=
    C.exists_numerical_step_with_profiles p₀.quiver.increasing hb hOld hprim
      M.all_positive_lr hf hmiss
  let q : Pair := ⟨paperQuiverOfPerpendicular L.reduced, a, b⟩
  have hq : q.IsStableNegative := (pair_isStableNegative_iff_shared q).mpr hstable
  exact ⟨q, ⟨hq, hLR⟩, hc, hs, ht, hcard, hprof⟩

/-- In either orientation, projection preserves all the profile covers. -/
theorem exists_smaller_pair_with_profiles (p : Pair) (M : FreshReductionState p)
    (hb : Sincere p.target) (hp : PrimitiveDimension p.target)
    (C : NumericalEulerCharacter (k := ℂ) p.source p.target)
    (f : MvPolynomial (RepVar p.target) ℂ) (hf : Irreducible f)
    (hmiss : ∀ B : CoordRep ℂ p.quiver.Vertex p.target, IsSemistable C.character B →
      MvPolynomial.eval (arrowCoords p.target p.target ℂ B) f ≠ 0) :
    ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
      p.sourceDegree ≤ q.sourceDegree ∧ q.targetDegree = p.targetDegree ∧
      Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex ∧ PreservesProfiles p q :=
  (show BoundaryStep p from (congrArg BoundaryStep (canonicalFinitePair_eq p)).mp
    (canonical_step p)) M hb hp C f hf hmiss

end StretchedLRFiniteness.Skeleton
