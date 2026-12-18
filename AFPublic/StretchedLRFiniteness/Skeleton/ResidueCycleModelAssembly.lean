/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.FinalModel
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAssignedLabels
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupVanishing

/-! # The residue-cycle input modulo actual geometric detection -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

/-- Exact geometric detection needed at the scope of the original residue-cycle input.
For every supplied decomposition on the same model, choose complete geometric labels
such that each positive generic Ext between distinct tests has an actual standard-cochain
adjugate entry nonzero modulo some pair of label ideals. No cycle, tuple, normalization,
weight or original-group divisibility is assumed here. -/
def GeometricResidueDetectionWithModel (Model : Pair → Type*) : Prop :=
  ∀ p : Pair, p.IsReduced → Model p → ∀ D : TestDecomposition p,
    ∃ labels : ∀ j, GeometricFactorLabels (D.test j).polynomial,
      PolynomialResidueDetection D labels

end StretchedLRFiniteness.Skeleton
