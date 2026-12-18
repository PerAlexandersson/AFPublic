/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Cycle
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdCodimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Final presentations and model-scoped finiteness inputs -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction

universe u

/-- Target-side endpoint of the presenting-open reduction in `models-proposition-1`.
The quotient type can be retained unchanged through exceptional reductions. -/
structure FinalTargetPresentation (p : Pair) where
  presentingOpen : StablePresentingOpen (k := ℂ) p.target (coordLeftEulerWeight p.source)
  quotient : Type
  orbit : OrbitPresentation presentingOpen.points quotient
  rigidity : DivisorWeightRigidity presentingOpen.points
  codim_two : ComplementCodimensionAtLeastTwo presentingOpen.points

/-- Reciprocal endpoint, with the original source's right Euler character.
This is the source-side presentation, not a second copy of the target character. -/
structure FinalSourcePresentation (p : Pair) where
  presentingOpen : StablePresentingOpen (k := ℂ) p.source (eulerWeightRight p.target)
  quotient : Type
  orbit : OrbitPresentation presentingOpen.points quotient
  rigidity : DivisorWeightRigidity presentingOpen.points
  codim_two : ComplementCodimensionAtLeastTwo presentingOpen.points

/-- The two concrete final presentations produced by the reduced-pair construction.
Smooth/projective/fine geometry, full faithfulness, and Ext purity are not inferred
from this closed-point interface; P5 and the residue input remain explicit below. -/
structure FinalModel (p : Pair) where
  target : FinalTargetPresentation p
  source : FinalSourcePresentation p

/-- P4 with presentation provenance; companion `models-proposition-1` and reduced-pair
construction items 4--7. Constructing this witness, including rigidity at every step,
remains an input and is stronger than forgetting the presentation. -/
def ReducedPairWithModelExists (Model : Pair → Type u) : Prop :=
  ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D → ∃ R : ℕ,
    ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = k →
      R < p.toPair.sourceDegree → R < p.toPair.targetDegree →
        ∃ q : Pair, q.coeff = k ∧ q.IsReduced ∧ HasLRSubpairRealizations q ∧
          p.toPair.sourceDegree ≤ q.sourceDegree ∧
          p.toPair.targetDegree ≤ q.targetDegree ∧ Nonempty (Model q)

/-- P5 restricted to the models produced by P4; companion `factors-proposition-3`,
`local-theorem-1`, `albanese-theorem-1`, and `albanese-consequences-for-lr-finiteness`.
No assertion for every affine reduced pair is required. -/
def IrreducibleBranchWithModel (Model : Pair → Type u) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p →
      Model p → p.DetIrreducible → min p.sourceDegree p.targetDegree ≤ A

/-- The actual residue system and cycle realization on the same final model.
Companion `local-extension-blocks-and-residues`, `factors-proposition-5`,
`factors-proposition-6`, and `core-lemma-3`. Full faithfulness and Ext-sheaf purity
belong to the proof of this named input, not to the affine reducedness predicate. -/
def ExtensionResidueCycleInputWithModel (Model : Pair → Type u) : Prop :=
  ∀ p : Pair, p.IsReduced → Model p → ∀ D : TestDecomposition p,
    ∃ S : ExtensionResidueSystem D, CycleResidueRealizationInput D S

/-- Model-scoped P7, keeping the smaller-coefficient premise and both degree thresholds.
Companion `core-lemma-3`. -/
def CoreLemma3WithModel (Model : Pair → Type u) : Prop :=
  ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D → ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p → Model p →
      ¬ p.DetIrreducible → B < p.sourceDegree → B < p.targetDegree →
        Nonempty (TestRelation p)

/-- Completion at one coefficient, on pairs carrying a model.
The smaller-coefficient premise needed to obtain this bound is retained by its consumer. -/
def ReducibleBranchAtWithModel (Model : Pair → Type u) (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p → Model p →
      B < p.sourceDegree → B < p.targetDegree → p.DetIrreducible

end StretchedLRFiniteness.Skeleton
