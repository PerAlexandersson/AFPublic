/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FramedLift
public import AFPublic.StretchedLRFiniteness.Skeleton.KaehlerRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.KaehlerRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import Mathlib.Tactic

/-!
# Comparing adjugate column variations with differentials

We apply the framed estimate of `local-theorem-1` on both sides.
The comparison hypothesis pairs a space of classes on the complex
determinant fiber with regular forms on the individual flag field.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction Derivation

variable {N k I : Type} [Field N] [Field k] [Algebra k N]

open Classical in
/-- On one side we require a class map and as many independent
regular closed forms as there are coordinates in its target. -/
def ColumnClasses (p : Pair) (k : Type) [Field k] [Algebra k N] (z : I → N) : Prop :=
  let L := IntermediateField.adjoin k (Set.range z)
  ∃ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : Quiver.CoordRep ℂ p.quiver.Vertex p.source)
    (hf : Irreducible (rightSchofieldMatrix τ U).det)
    (n : ℕ) (ω : Fin n → KaehlerDifferential k L),
    HasColumnComparison p τ U hf n ∧ LinearIndependent k ω ∧
      ∀ i, KaehlerDifferential.ValuativelyRegular (ω i) ∧ KaehlerDifferential.TensorClosed (ω i)

theorem ColumnClasses.differentials {p : Pair} {z : I → N}
    (h : ColumnClasses p k z) (hp : p.IsReduced) :
    HasFlagDifferentials k z p.sourceDegree (p.coeff - 1) := by
  obtain ⟨τ, U, hf, n, ω, hc, hi, hω⟩ := h
  exact ⟨n, ω, source_degree_le_of_column_comparison hp τ U hf hc, hi, hω⟩

/-- The outstanding comparison on a terminal pair and its reciprocal. -/
def ColumnRecovery : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff → HasLRSubpairRealizations p →
    InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra ℂ k] [IsScalarTower ℂ k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ∀ (x : RepVar p.source → k) (y : RepVar p.target → k),
      AlgebraicIndependent ℂ (Sum.elim x y) →
      algebraMap k N ∘ x = chartMap z → algebraMap k N ∘ y = chartMap w →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k →
      ColumnClasses p k z ∧ ColumnClasses (reciprocalPair p) k w

/-- The two column comparisons supply the degree estimates on the flag fields. -/
theorem ColumnRecovery.kaehler (h : ColumnRecovery) : KaehlerRecovery := by
  intro Q a b c p hterm hp hk hLR hr N k _ _ _ _ _ _ _ _ _ z w hd x y hi hx hy ha
  obtain ⟨hz, hw⟩ := h Q a b c hterm hp hk hLR hr N k z w hd x y hi hx hy ha
  refine ⟨hz.differentials hp, ?_⟩
  simpa only [reciprocalPair_sourceDegree, reciprocalPair_coeff] using
    hw.differentials (reciprocalPair_reduced p hp)

end StretchedLRFiniteness.Skeleton
