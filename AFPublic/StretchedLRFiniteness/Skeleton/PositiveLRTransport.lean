/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmPositiveLR
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs

/-! # The general positive three-arm dictionary fills P4's LR record -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction

/-- No extra LR admissibility input is needed once the quiver dictionary is proved. -/
theorem hasLRSubpairRealizations_of_allPositive (p : Pair)
    (h : AllPositivePairsHaveLRRealizations ℂ p.quiver.Vertex) : HasLRSubpairRealizations p := by
  intro a b hab
  obtain ⟨lam, mu, nu, hN, hM⟩ := h a b hab.1 hab.2
  exact ⟨⟨lam, mu, nu⟩, hN, hM⟩

end StretchedLRFiniteness.Skeleton
