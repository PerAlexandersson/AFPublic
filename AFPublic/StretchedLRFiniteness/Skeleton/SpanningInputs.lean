/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.StretchedLRFiniteness.Skeleton.AbsoluteIrreducibility
import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeModelAssembly

@[expose] public section

namespace StretchedLRFiniteness.PaperInputs

open Skeleton

theorem algebraicallyClosedSincereSpanning :
    Quiver.RepSpace.Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0} :=
  Quiver.RepSpace.Spanning.algebraicallyClosedSincereSpanningInput

theorem supportedDiagonalMixedPrimeSimplicity : SupportedDiagonalMixedPrimeSimplicityInput :=
  Skeleton.supportedDiagonalMixedPrimeSimplicityInput

/-- Global characteristic-zero spanning is a consequence of the literature input
by the proved support reduction and A8 algebraic-closure descent. -/
theorem globalFactorDeterminantalSpanning : GlobalFactorDeterminantalSpanningInput := by
  exact globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    algebraicallyClosedSincereSpanning

theorem factorGroupDecomposition : FactorGroupDecompositionInput := by
  exact factorGroupDecomposition_of_globalDeterminantalSpanning globalFactorDeterminantalSpanning

theorem terminalTestRefinement : TerminalTestRefinementInput := by
  exact terminalTestRefinementInput_of_determinantalSpanning
    (refinementDeterminantalSpanningInput_of_globalSpanning globalFactorDeterminantalSpanning)

end StretchedLRFiniteness.PaperInputs
