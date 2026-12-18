/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalBoundaryPairStep
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
public import AFPublic.StretchedLRFiniteness.Skeleton.FreshSupportDeletion
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalNoBoundaryCertificates
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Fresh numerical terminal reduction with no geometric provider -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

/-- Actual endpoint numerical data. No model or section-surjectivity field is assumed. -/
structure NumericalTerminalCertificate (p : Pair) where
  character : NumericalEulerCharacter (k := ℂ) p.source p.target
  no_boundary : ¬ HasDivisorialComplement
    {B : CoordRep ℂ p.quiver.Vertex p.target | IsSemistable character.character B}

end StretchedLRFiniteness.Skeleton
