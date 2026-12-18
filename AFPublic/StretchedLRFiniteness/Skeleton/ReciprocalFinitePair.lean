/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.FreshAlgebraicModelReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeOpposite
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Actual reciprocal paper pairs and their fresh reduction states -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

@[expose] def reciprocalFiniteQuiver (Q : FiniteAcyclicQuiver) : FiniteAcyclicQuiver where
  Vertex := Q.Vertexᵒᵖ
  quiver := inferInstance
  vertices := inferInstance
  arrows := inferInstance
  height := fun i ↦ Finset.univ.sup Q.height - Q.height i.unop
  increasing := by exact isAcyclicBy_opposite Q.increasing

@[expose] def reciprocalPair (p : Pair) : Pair where
  quiver := reciprocalFiniteQuiver p.quiver
  source := fun i ↦ p.target i.unop
  target := fun i ↦ p.source i.unop

theorem reciprocalPair_coeff (p : Pair) : (reciprocalPair p).coeff = p.coeff :=
  circ_opposite_of_acyclic p.quiver.increasing p.source p.target

theorem reciprocalPair_sourceDegree (p : Pair) :
    (reciprocalPair p).sourceDegree = p.targetDegree := by
  change (eulerDegree (fun i : p.quiver.Vertexᵒᵖ ↦ p.target i.unop)).toNat =
    (eulerDegree p.target).toNat
  rw [eulerDegree_opposite]

theorem reciprocalPair_targetDegree (p : Pair) :
    (reciprocalPair p).targetDegree = p.sourceDegree := by
  change (eulerDegree (fun i : p.quiver.Vertexᵒᵖ ↦ p.source i.unop)).toNat =
    (eulerDegree p.source).toNat
  rw [eulerDegree_opposite]

theorem reciprocalPair_card (p : Pair) :
    Fintype.card (reciprocalPair p).quiver.Vertex = Fintype.card p.quiver.Vertex :=
  Fintype.card_congr (Opposite.equivToOpposite (α := p.quiver.Vertex)).symm

theorem FreshReductionState.reciprocal {p : Pair} (M : FreshReductionState p) :
    FreshReductionState (reciprocalPair p) := by
  refine ⟨(pair_isStableNegative_iff_shared _).mpr ?_, ?_⟩
  · exact ((pair_isStableNegative_iff_shared p).mp M.stable_negative).opposite
      p.quiver.increasing
  · exact allPositivePairsHaveLRRealizations_opposite p.quiver.increasing M.all_positive_lr

end StretchedLRFiniteness.Skeleton
