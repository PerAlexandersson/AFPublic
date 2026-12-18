/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Polarization
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Tactic

/-!
# Arrow multidegrees of universal path matrices

## Main declarations

* `pathArrowDegree`
* `pathArrowDegree_comp`
* `universalPathMatrix_isWeightedHomogeneous`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {Q : Type*} [Quiver Q]

/-- The arrow occurrence multidegree of a directed path, retaining parallel-arrow labels. -/
def pathArrowDegree {i j : Q} (p : Path i j) : ArrowIndex Q →₀ ℕ :=
  p.addWeight (fun {i j} e ↦ Finsupp.single (⟨i, j, e⟩ : ArrowIndex Q) 1)

/-- Arrow occurrence multidegrees add under path concatenation. -/
theorem pathArrowDegree_comp {i j l : Q} (p : Path i j) (q : Path j l) :
    pathArrowDegree (p.comp q) = pathArrowDegree p + pathArrowDegree q :=
  Path.addWeight_comp _ p q

variable {R : Type*} [CommRing R] (a : Q → ℕ)

/-- Each universal path entry is homogeneous in its actual arrow occurrence multidegree. -/
theorem universalPathMatrix_isWeightedHomogeneous {i j : Q} (p : Path i j)
    (r : Fin (a j)) (c : Fin (a i)) :
    (universalPathMatrix (R := R) a p r c).IsWeightedHomogeneous arrowWeight
      (pathArrowDegree p) := by
  classical
  induction p generalizing c with
  | nil =>
    simp only [universalPathMatrix, matrixPathValue, pathArrowDegree, Path.addWeight]
    by_cases h : r = c
    · subst c
      rw [Matrix.one_apply_eq]
      exact isWeightedHomogeneous_one R arrowWeight
    · rw [Matrix.one_apply_ne h]
      exact isWeightedHomogeneous_zero R arrowWeight 0
  | @cons b j p e hp =>
    simp only [universalPathMatrix, matrixPathValue, pathArrowDegree, Path.addWeight,
      Matrix.mul_apply, representationMatrix]
    rw [add_comm]
    apply IsWeightedHomogeneous.sum
    intro s _
    exact (isWeightedHomogeneous_X R arrowWeight (⟨⟨b, j, e⟩, r, s⟩ : RepVar a)).mul (hp s c)

end Quiver.RepSpace.Spanning
