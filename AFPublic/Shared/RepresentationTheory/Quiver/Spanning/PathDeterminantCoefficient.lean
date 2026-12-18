/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockContractionCoefficient
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
import Mathlib.Tactic

/-!
# Exact coefficients and specialization spans of path matrices

## Main declarations

* `PathStrandData`
* `coeff_det_taggedPathMatrix`
* `eval_det_taggedPathMatrix`
* `pathDeterminantContraction_mem_span`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {Q : Type*} [Quiver Q] (d : Q → ℕ) {S I J : Type*}

/-- Paths with ordered source and target determinant legs. The same strand set indexes both
coordinate spaces. The fiber equivalences require complete, unrepeated determinant blocks. -/
structure PathStrandData (S I J : Type*) where
  source : S → I
  target : S → J
  sourceVertex : I → Q
  targetVertex : J → Q
  sourceCoordinate : ∀ b, {s : S // source s = b} ≃ Fin (d (sourceVertex b))
  targetCoordinate : ∀ b, {s : S // target s = b} ≃ Fin (d (targetVertex b))
  path : ∀ s, Path (sourceVertex (source s)) (targetVertex (target s))

variable (D : PathStrandData d S I J)

/-- Local source coordinate of a strand, retaining its prescribed determinant order. -/
def PathStrandData.sourceLeg (s : S) : Fin (d (D.sourceVertex (D.source s))) :=
  D.sourceCoordinate (D.source s) ⟨s, rfl⟩

/-- Local target coordinate of a strand, retaining its prescribed determinant order. -/
def PathStrandData.targetLeg (s : S) : Fin (d (D.targetVertex (D.target s))) :=
  D.targetCoordinate (D.target s) ⟨s, rfl⟩

/-- Strand labels are exactly the coordinate slots of all source blocks. -/
def PathStrandData.sourceCoordinateEquiv : S ≃ Σ b, Fin (d (D.sourceVertex b)) :=
  (Equiv.sigmaFiberEquiv D.source).symm.trans (Equiv.sigmaCongrRight D.sourceCoordinate)

/-- Strand labels are exactly the coordinate slots of all target blocks. -/
def PathStrandData.targetCoordinateEquiv : S ≃ Σ b, Fin (d (D.targetVertex b)) :=
  (Equiv.sigmaFiberEquiv D.target).symm.trans (Equiv.sigmaCongrRight D.targetCoordinate)

section Ring

variable {R : Type*} [CommRing R]

/-- Embed each universal path matrix into its specified source and target blocks. -/
def pathStrandMatrices : S → Matrix S S (MvPolynomial (RepVar d) R) := by
  classical
  exact fun s r c ↦ if ht : D.target r = D.target s then
    if hs : D.source c = D.source s then
      universalPathMatrix (R := R) d (D.path s)
        (Fin.cast (congrArg (fun b ↦ d (D.targetVertex b)) ht) (PathStrandData.targetLeg d D r))
        (Fin.cast (congrArg (fun b ↦ d (D.sourceVertex b)) hs) (PathStrandData.sourceLeg d D c))
    else 0
  else 0

/-- No strand contributes an entry outside its own source and target blocks. -/
theorem pathStrandMatrices_support (s r c : S)
    (h : D.target r ≠ D.target s ∨ D.source c ≠ D.source s) :
    pathStrandMatrices (R := R) d D s r c = 0 := by
  classical
  rcases h with h | h
  · simp [pathStrandMatrices, h]
  · by_cases ht : D.target r = D.target s
    · simp [pathStrandMatrices, ht, h]
    · simp [pathStrandMatrices, ht]

variable [Fintype S] [DecidableEq S]

/-- The universal block path matrix with one independent scalar tag per strand. -/
def taggedPathMatrix : Matrix S S (MvPolynomial S (MvPolynomial (RepVar d) R)) :=
  taggedMatrixSum (pathStrandMatrices d D)

/-- The literal unnormalized source/target alternating contraction of the path matrices. -/
def pathDeterminantContraction : MvPolynomial (RepVar d) R :=
  blockAlternatingContraction D.source D.target (pathStrandMatrices d D)

/-- The exact A4 path coefficient in intrinsic block-permutation coordinates.
Rows and columns are indexed by strands, and no factorial or matching sign is introduced. -/
theorem coeff_det_taggedPathMatrix :
    (Matrix.det (taggedPathMatrix (R := R) d D)).coeff (squarefreeExponent S) =
      pathDeterminantContraction d D :=
  coeff_det_taggedMatrixSum_block D.source D.target _ (pathStrandMatrices_support d D)

/-- Specializing all scalar tags yields a genuine block matrix of linear combinations of paths. -/
def specializedPathMatrix (c : S → R) : Matrix S S (MvPolynomial (RepVar d) R) :=
  fun r t ↦ ∑ s, C (c s) * pathStrandMatrices d D s r t

/-- Scalar specialization of a tagged path determinant commutes with the determinant. -/
theorem eval_det_taggedPathMatrix (c : S → R) :
    eval (fun s ↦ C (c s)) (Matrix.det (taggedPathMatrix (R := R) d D)) =
      Matrix.det (specializedPathMatrix d D c) := by
  refine ((eval (fun s ↦ C (c s))).map_det _).trans (congrArg Matrix.det ?_)
  funext r t
  change eval (fun s ↦ C (c s))
    (∑ s, monomial (Finsupp.single s 1) (pathStrandMatrices (R := R) d D s r t)) = _
  simp only [map_sum, eval_monomial, Finsupp.prod_single_index, pow_zero, pow_one,
    specializedPathMatrix, mul_comm]

end Ring

section Field

variable {k : Type*} [Field k] [Infinite k] [Fintype S] [DecidableEq S]

/-- The span of actual scalar specializations of the fixed path matrix. -/
def pathDeterminantSpan : Submodule k (MvPolynomial (RepVar d) k) :=
  Submodule.span k (Set.range fun c : S → k ↦ Matrix.det (specializedPathMatrix d D c))

/-- Interpolation turns the exact path coefficient into a span of actual path determinants. -/
theorem pathDeterminantContraction_mem_span :
    pathDeterminantContraction (R := k) d D ∈ pathDeterminantSpan d D := by
  rw [← coeff_det_taggedPathMatrix]
  refine coeff_mem_of_forall_eval_mem (k := k) (Matrix.det (taggedPathMatrix (R := k) d D))
    (pathDeterminantSpan (k := k) d D) (fun c ↦ ?_) (squarefreeExponent S)
  change eval (fun s ↦ C (c s)) (Matrix.det (taggedPathMatrix d D)) ∈ _
  rw [eval_det_taggedPathMatrix]
  exact Submodule.subset_span ⟨c, rfl⟩

end Field

end Quiver.RepSpace.Spanning
