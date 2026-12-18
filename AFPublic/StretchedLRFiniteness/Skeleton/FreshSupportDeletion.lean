/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FreshAlgebraicModelReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeDeleteVertex
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeDegreeCertificates
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The literal support-zero branch of fresh paper-pair reduction -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

@[expose] def deleteFiniteQuiver (Q : FiniteAcyclicQuiver) (v : Q.Vertex) :
    FiniteAcyclicQuiver := by
  classical
  exact {
    Vertex := DeletedVertex v
    quiver := deletedVertexQuiver v
    vertices := inferInstance
    arrows := inferInstance
    height := fun i ↦ Q.height i.val
    increasing := fun i j hf ↦ Q.increasing i.val j.val hf }

@[expose] def deletePair (p : Pair) (v : p.quiver.Vertex) : Pair where
  quiver := deleteFiniteQuiver p.quiver v
  source := fun i ↦ p.source i.val
  target := fun i ↦ p.target i.val

/-- The nonterminal branch deletes a simultaneous zero and preserves both degrees exactly. -/
theorem exists_smaller_pair_of_not_sincere (p : Pair) (M : FreshReductionState p)
    (hn : ¬ Sincere p.target) :
    ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
      p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
      Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp hn
  have hb : p.target v = 0 := by lia
  have h := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  have ha := (h.zero_iff p.quiver.increasing v).mpr hb
  let q := deletePair p v
  have hq : FreshReductionState q :=
    ⟨(pair_isStableNegative_iff_shared q).mpr (h.deleteVertex v ha hb),
      allPositivePairsHaveLRRealizations_deleteVertex M.all_positive_lr v⟩
  have hc : q.coeff = p.coeff := circ_deleteVertex v ha hb
  have hs : q.sourceDegree = p.sourceDegree :=
    congrArg Int.toNat (eulerDegree_deleteVertex p.source v ha)
  have ht : q.targetDegree = p.targetDegree :=
    congrArg Int.toNat (eulerDegree_deleteVertex p.target v hb)
  have hcard : Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex := by
    have hh := deleteVertex_card v
    change Fintype.card (DeletedVertex v) < Fintype.card p.quiver.Vertex
    lia
  exact ⟨q, hq, hc, hs.ge, ht.ge, hcard⟩

end StretchedLRFiniteness.Skeleton
