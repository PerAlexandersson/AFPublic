/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The factor-group and terminal-test construction interfaces

## Main declarations

* `FactorGroupDecompositionData`: prime-group data from `factors-proposition-1`.
* `TerminalTestRefinementData`: the outputs of the terminating test refinement.
* `exists_testDecomposition`: assembly of these two construction stages.
* `FactorGroupDecompositionInput`, `TerminalTestRefinementInput`: exact remaining Props.

Source: companion `factors-proposition-1` and the paragraphs before `core-lemma-3`.
The recursive refinement, spanning, and saturation arguments are explicit inputs, not
claimed as proved. In particular terminal target integrality is included in the refinement
input. The assembly retains both newly required split-target fields of `TestDecomposition`.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- The factor-group conclusions, before refining any source group into tests. -/
structure FactorGroupDecompositionData (p : Pair) where
  groupCount : ℕ
  groupSource : Fin groupCount → p.quiver.Vertex → ℕ
  groupTarget : Fin groupCount → p.quiver.Vertex → ℕ
  source_sum : ∀ v, ∑ g, groupSource g v = p.source v
  target_sum : ∀ v, ∑ g, groupTarget g v = p.target v
  source_nonzero : ∀ g, groupSource g ≠ 0
  target_nonzero : ∀ g, groupTarget g ≠ 0
  cross_circ_one : ∀ g h, g ≠ h → circ ℂ (groupSource g) (groupTarget h) = 1
  indexing : AIdx p.source p.target ≃ VIdx p.source p.target
  polynomial : Fin groupCount → MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ
  irreducible : ∀ g, Irreducible (polynomial g)
  distinct : ∀ g h, Associated (polynomial g) (polynomial h) → g = h
  factorization : Associated (determinantPolynomial indexing) (∏ g, polynomial g)
  source_character : ∀ g, atGenericTarget (polynomial g) ∈
    semiInvariants (TargetFunctionField p.target) p.source (eulerWeightRight (groupTarget g))
  target_character : ∀ g, atGenericTarget (MvPolynomial.rename Sum.swap (polynomial g)) ∈
    semiInvariants (TargetFunctionField p.source) p.target (eulerWeightLeft (groupSource g))
  full_unit : Submodule.span ℂ (Set.range
      fun A : CoordRep ℂ p.quiver.Vertex p.source ↦ targetDeterminant indexing A) =
    semiInvariants ℂ p.target (eulerWeightLeft p.source)
  split_evaluation_separates : ∀ g (s : MvPolynomial (RepVar p.target) ℂ),
    s ∈ semiInvariants ℂ p.target (eulerWeightLeft (groupSource g)) →
    (∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (groupTarget h),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ
        ((funext target_sum) ▸ coordinateDirectSum groupTarget B)) s = 0) → s = 0

/-- The exact endpoint of refinement by smaller source dimensions, including integrality. -/
structure TerminalTestRefinementData {p : Pair} (F : FactorGroupDecompositionData p) where
  count : ℕ
  dimension : Fin count → p.quiver.Vertex → ℕ
  dimension_sum : ∀ v, ∑ i, dimension i v = p.source v
  nonzero : ∀ i, dimension i ≠ 0
  group : Fin count → Fin F.groupCount
  groups_nonempty : Function.Surjective group
  source_refines : ∀ g v,
    ∑ i, (if group i = g then dimension i v else 0) = F.groupSource g v
  test : ∀ i, ReducedDeterminant (dimension i) p.target
  generic_irreducible : ∀ i, Irreducible (atGenericTarget (test i).polynomial)
  target_integral : ∀ i, MvPolynomial.Generically ℂ
    fun x : RepVar (dimension i) → ℂ ↦ Irreducible (targetDeterminant (test i).indexing
      ((arrowCoords (dimension i) (dimension i) ℂ).symm x))
  spans_group : ∀ g, Submodule.span ℂ (Set.range
      fun A : ∀ i, CoordRep ℂ p.quiver.Vertex (dimension i) ↦
        ∏ i, if group i = g then targetDeterminant (test i).indexing (A i) else 1) =
    semiInvariants ℂ p.target (eulerWeightLeft (F.groupSource g))
  spans : Submodule.span ℂ (Set.range
      fun A : ∀ i, CoordRep ℂ p.quiver.Vertex (dimension i) ↦
        ∏ i, targetDeterminant (test i).indexing (A i)) =
    Submodule.span ℂ (Set.range fun A : CoordRep ℂ p.quiver.Vertex p.source ↦
      targetDeterminant F.indexing A)

/-- Explicit assembly preserves all group and terminal-test conclusions. -/
def TerminalTestRefinementData.toTestDecomposition {p : Pair}
    {F : FactorGroupDecompositionData p} (T : TerminalTestRefinementData F) :
    TestDecomposition p where
  count := T.count
  dimension := T.dimension
  dimension_sum := T.dimension_sum
  nonzero := T.nonzero
  groupCount := F.groupCount
  group := T.group
  groups_nonempty := T.groups_nonempty
  groupSource := F.groupSource
  groupTarget := F.groupTarget
  source_refines := T.source_refines
  target_sum := F.target_sum
  group_source_nonzero := F.source_nonzero
  group_target_nonzero := F.target_nonzero
  cross_circ_one := F.cross_circ_one
  test := T.test
  generic_irreducible := T.generic_irreducible
  target_integral := T.target_integral
  indexing := F.indexing
  groupPolynomial := F.polynomial
  group_irreducible := F.irreducible
  group_distinct := F.distinct
  group_factorization := F.factorization
  group_source_character := F.source_character
  group_target_character := F.target_character
  spans_group := T.spans_group
  spans := T.spans
  full_unit := F.full_unit
  group_split_evaluation_separates := F.split_evaluation_separates

/-- Remaining factorization input: prime groups, cross circle one, and split separation.
This includes the determinantal-spanning consequences of `factors-proposition-1`. -/
def FactorGroupDecompositionInput : Prop :=
  ∀ p : Pair, p.IsReduced → ¬ p.DetIrreducible → Nonempty (FactorGroupDecompositionData p)

/-- Remaining refinement input: termination with one mixed prime, spanning at every split,
and terminal target integrality by saturation and unit squarefreeness. -/
def TerminalTestRefinementInput : Prop :=
  ∀ p : Pair, p.IsReduced → ∀ F : FactorGroupDecompositionData p,
    Nonempty (TerminalTestRefinementData F)

/-- Construction of the actual test decomposition from the two precise construction inputs. -/
theorem exists_testDecomposition (hFactor : FactorGroupDecompositionInput)
    (hRefine : TerminalTestRefinementInput) (p : Pair) (hp : p.IsReduced)
    (hred : ¬ p.DetIrreducible) : Nonempty (TestDecomposition p) := by
  obtain ⟨F⟩ := hFactor p hp hred
  obtain ⟨T⟩ := hRefine p hp F
  exact ⟨T.toTestDecomposition⟩

end StretchedLRFiniteness.Skeleton
