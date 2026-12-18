/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.SplitSlotFrameChange
public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1Split
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # One source-smooth point suffices for the diagonal consumers -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

namespace TestRelation.SplitDiagonalFamily

variable {p : Pair} {T : TestRelation p} (S : T.SplitDiagonalFamily)

/-- One source-smooth zero of the actual column polynomial over this family's
specified target open. No condition is imposed on its other divisor components. -/
def HasSourceSmoothPoint : Prop :=
  ∃ (y : RepVar (T.decomposition.groupTarget (T.decomposition.group T.column)) → ℂ)
    (x : RepVar (T.decomposition.dimension T.column) → ℂ)
    (s : RepVar (T.decomposition.dimension T.column)),
    MvPolynomial.eval y S.openPolynomial ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) S.columnDiagonal.polynomial = 0 ∧
      MvPolynomial.eval (Sum.elim x y)
        (MvPolynomial.pderiv (Sum.inl s) S.columnDiagonal.polynomial) ≠ 0

/-- A single source-smooth point supplies the whole split specialization, including
its transverse line and simple rational root. The row diagonal is retained explicitly
for character transport. No character or P6 input is needed. -/
theorem exists_splitSpecialization_of_simplePoint (hPoint : S.HasSourceSmoothPoint) :
    ∃ X : T.SplitSpecialization, X.diagonal = S.rowDiagonal := by
  obtain ⟨y, x, s, hy, hx, hs⟩ := hPoint
  have hx' : MvPolynomial.eval x (atComplexTarget S.columnDiagonal.polynomial y) = 0 := by
    rwa [eval_atComplexTarget]
  have hs' : MvPolynomial.eval x (MvPolynomial.pderiv s
      (atComplexTarget S.columnDiagonal.polynomial y)) ≠ 0 := by
    rwa [pderiv_atComplexTarget, eval_atComplexTarget]
  obtain ⟨line, h0, h1⟩ := exists_simple_root_line_of_associated_map
    (algebraMap ℂ _) (S.column_diagonal y hy) x s hx' hs'
  exact ⟨{
    diagonal := S.rowDiagonal
    point := S.point y
    row_nonzero := S.row_nonzero y hy
    row_diagonal := S.row_diagonal y hy
    line := line
    root := 0
    root_zero := h0
    root_simple := h1 }, rfl⟩

/-- These are exactly the two conclusions used by the final diagonal consumers:
the row's character exclusion and one source-smooth point of the column. -/
theorem false_of_characterExclusion_and_simplePoint
    (hrow : SupportedCharacterExclusion S.rowDiagonal)
    (hPoint : S.HasSourceSmoothPoint) : False := by
  obtain ⟨X, hX⟩ := S.exists_splitSpecialization_of_simplePoint hPoint
  apply T.not_of_splitSpecialization_of_characterExclusion X
  rwa [hX]

/-- The row's character exclusion is supplied by the existing DW/frame-change proof.
The only additional hypothesis on this family is the single column point. -/
theorem false_of_globalSpanning_and_simplePoint
    (hDW : GlobalFactorDeterminantalSpanningInput) (hPoint : S.HasSourceSmoothPoint) :
    False := by
  exact S.false_of_characterExclusion_and_simplePoint
    (supported_character_exclusion_of_globalSpanning hDW p.quiver S.rowDiagonal) hPoint

end TestRelation.SplitDiagonalFamily

/-- The remaining geometric input at the exact scope of the final consumers.
For each reduced admissible relation we may choose one valid split-diagonal family
and one source-smooth zero above its own specified target open. This asks neither for
all families nor for squarefreeness of all components. It is not asserted as a theorem. -/
def SupportedDiagonalSmoothPointInput : Prop :=
  ∀ (p : Pair), p.IsReduced → HasLRSubpairRealizations p → ∀ T : TestRelation p,
    ∃ S : T.SplitDiagonalFamily, S.HasSourceSmoothPoint

/-- At the relation consumer, only DW spanning and the scoped point input remain. -/
theorem TestRelation.false_of_globalSpanning_and_diagonalSmoothPoint
    {p : Pair} (T : TestRelation p) (hDW : GlobalFactorDeterminantalSpanningInput)
    (hPoint : SupportedDiagonalSmoothPointInput) (hp : p.IsReduced)
    (hLR : HasLRSubpairRealizations p) : False := by
  obtain ⟨S, hS⟩ := hPoint p hp hLR T
  exact S.false_of_globalSpanning_and_simplePoint hDW hS

end StretchedLRFiniteness.Skeleton
