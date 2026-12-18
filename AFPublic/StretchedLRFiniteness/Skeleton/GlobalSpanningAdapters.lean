/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
public import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
public import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import AFPublic.StretchedLRFiniteness.Skeleton.AbsoluteIrreducibility
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Paper adapters for sincere algebraically closed determinantal spanning

## Main declarations

* `globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input`:
  the proved support and field descent supplies the global factor input.
* `refinementDeterminantalSpanningInput_of_globalSpanning`: the global input supplies
  all three fields and orientations needed by terminal refinement.

Sources: Derksen--Weyman (2000), Theorem 1; Schofield--Van den Bergh (2001),
arXiv:math/9907174v1, Theorem 2.3 and Section 3; Derksen--Weyman,
arXiv:math/0608288v2, Theorem 2.3; companion `factors-proposition-1` and
`core-the-relation-from-a-cycle-of-extensions`; worksheet A9.
The sincere algebraically closed input remains an explicit hypothesis.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace

/-- A8 supplies arbitrary support and characteristic-zero coefficient fields from
the sincere algebraically closed input, including the factor function fields. -/
theorem globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    (hS : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0}) :
    GlobalFactorDeterminantalSpanningInput := by
  intro Q k _ _ a
  exact Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a Q.increasing

/-- Apply global spanning to the original and opposite quivers, over the complex
numbers and the required target function fields. -/
theorem refinementDeterminantalSpanningInput_of_globalSpanning
    (hDW : GlobalFactorDeterminantalSpanningInput) : RefinementDeterminantalSpanningInput := by
  intro Q
  exact ⟨hDW Q ℂ, hDW (factorOppositeQuiver Q) ℂ,
    fun d a ↦ hDW (factorOppositeQuiver Q) (TargetFunctionField d) a⟩

end StretchedLRFiniteness.Skeleton
