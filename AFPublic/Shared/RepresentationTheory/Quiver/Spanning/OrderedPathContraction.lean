/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FiberPermutations
import Mathlib.Tactic

/-!
# Ordered path contractions and determinant coefficients

## Main declarations

* `coeff_det_taggedPathMatrix_ordered`
* `orderedPathContraction_mem_span`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {Q S I J : Type*} [Quiver Q] (d : Q → ℕ) (D : PathStrandData d S I J)

/-- Independent source bracket permutations, lifted to the actual strands. -/
def sourceStrandPermutation
    (σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b)))) : Equiv.Perm S :=
  liftFiberPerms D.source (fun b ↦ (D.sourceCoordinate b).symm.permCongr (σ b))

/-- Independent target bracket permutations, lifted to the actual strands. -/
def targetStrandPermutation
    (τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b)))) : Equiv.Perm S :=
  liftFiberPerms D.target (fun b ↦ (D.targetCoordinate b).symm.permCongr (τ b))

/-- Source bracket permutations preserve their source block. -/
theorem sourceStrandPermutation_preserves
    (σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b)))) (s : S) :
    D.source (sourceStrandPermutation d D σ s) = D.source s :=
  (((D.sourceCoordinate (D.source s)).symm.permCongr (σ (D.source s))) ⟨s, rfl⟩).property

/-- Target bracket permutations preserve their target block. -/
theorem targetStrandPermutation_preserves
    (τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b)))) (s : S) :
    D.target (targetStrandPermutation d D τ s) = D.target s :=
  (((D.targetCoordinate (D.target s)).symm.permCongr (τ (D.target s))) ⟨s, rfl⟩).property

private theorem coordinate_cast {A B : Type*} (f : A → B) (n : B → ℕ)
    (E : ∀ b, {s : A // f s = b} ≃ Fin (n b)) (s : A) (b : B) (h : f s = b) :
    Fin.cast (congrArg n h) (E (f s) ⟨s, rfl⟩) = E b ⟨s, h⟩ := by
  subst b
  rfl

/-- Lifted source permutations act by the literal prescribed source coordinate order. -/
theorem sourceStrandPermutation_coordinate
    (σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b)))) (s : S) :
    Fin.cast (congrArg (fun b ↦ d (D.sourceVertex b))
      (sourceStrandPermutation_preserves d D σ s))
        (PathStrandData.sourceLeg d D (sourceStrandPermutation d D σ s)) =
      σ (D.source s) (PathStrandData.sourceLeg d D s) := by
  rw [PathStrandData.sourceLeg, coordinate_cast]
  change D.sourceCoordinate (D.source s)
    ((D.sourceCoordinate (D.source s)).symm
      (σ (D.source s) (PathStrandData.sourceLeg d D s))) = _
  exact (D.sourceCoordinate (D.source s)).apply_symm_apply _

/-- Lifted target permutations act by the literal prescribed target coordinate order. -/
theorem targetStrandPermutation_coordinate
    (τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b)))) (s : S) :
    Fin.cast (congrArg (fun b ↦ d (D.targetVertex b))
      (targetStrandPermutation_preserves d D τ s))
        (PathStrandData.targetLeg d D (targetStrandPermutation d D τ s)) =
      τ (D.target s) (PathStrandData.targetLeg d D s) := by
  rw [PathStrandData.targetLeg, coordinate_cast]
  change D.targetCoordinate (D.target s)
    ((D.targetCoordinate (D.target s)).symm
      (τ (D.target s) (PathStrandData.targetLeg d D s))) = _
  exact (D.targetCoordinate (D.target s)).apply_symm_apply _

/-- Matrix entries at lifted leg permutations are exactly the ordered local entries. -/
theorem pathStrandMatrices_permuted {R : Type*} [CommRing R]
    (σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b))))
    (τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b)))) (s : S) :
    pathStrandMatrices (R := R) d D s
        (targetStrandPermutation d D τ s) (sourceStrandPermutation d D σ s) =
      universalPathMatrix d (D.path s)
        (τ (D.target s) (PathStrandData.targetLeg d D s))
        (σ (D.source s) (PathStrandData.sourceLeg d D s)) := by
  dsimp only [pathStrandMatrices]
  rw [dite_eq_left (targetStrandPermutation_preserves d D τ s),
    dite_eq_left (sourceStrandPermutation_preserves d D σ s),
    targetStrandPermutation_coordinate, sourceStrandPermutation_coordinate]

variable [Fintype S] [DecidableEq S] [Fintype I] [Fintype J]

omit [Fintype J] in
/-- The source lift has exactly the product of the source bracket signs. -/
theorem sign_sourceStrandPermutation
    (σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b)))) :
    Equiv.Perm.sign (sourceStrandPermutation d D σ) = ∏ b, Equiv.Perm.sign (σ b) := by
  classical
  rw [sourceStrandPermutation, sign_liftFiberPerms]
  exact Finset.prod_congr rfl fun b _ ↦ Equiv.Perm.sign_permCongr _ _

omit [Fintype I] in
/-- The target lift has exactly the product of the target bracket signs. -/
theorem sign_targetStrandPermutation
    (τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b)))) :
    Equiv.Perm.sign (targetStrandPermutation d D τ) = ∏ b, Equiv.Perm.sign (τ b) := by
  classical
  rw [targetStrandPermutation, sign_liftFiberPerms]
  exact Finset.prod_congr rfl fun b _ ↦ Equiv.Perm.sign_permCongr _ _

variable [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
/-- Source block sums can be written using their prescribed `Fin` coordinate orders. -/
theorem sum_sourceStrandPermutations {A : Type*} [AddCommMonoid A] (F : Equiv.Perm S → A) :
    (∑ σ ∈ fiberPreservingPerms D.source, F σ) =
      ∑ σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b))), F (sourceStrandPermutation d D σ) := by
  classical
  rw [sum_fiberPreservingPerms]
  exact (Equiv.sum_comp (Equiv.piCongrRight (fun b ↦ (D.sourceCoordinate b).symm.permCongr))
    (fun σ ↦ F (liftFiberPerms D.source σ))).symm

omit [Fintype I] [DecidableEq I] in
/-- Target block sums can be written using their prescribed `Fin` coordinate orders. -/
theorem sum_targetStrandPermutations {A : Type*} [AddCommMonoid A] (F : Equiv.Perm S → A) :
    (∑ τ ∈ fiberPreservingPerms D.target, F τ) =
      ∑ τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b))), F (targetStrandPermutation d D τ) := by
  classical
  rw [sum_fiberPreservingPerms]
  exact (Equiv.sum_comp (Equiv.piCongrRight (fun b ↦ (D.targetCoordinate b).symm.permCongr))
    (fun τ ↦ F (liftFiberPerms D.target τ))).symm

variable {R : Type*} [CommRing R]

/-- The blueprint's literal contraction: one unnormalized alternation per ordered source
and target determinant block, followed by multiplication of the path entries. -/
def orderedPathContraction : MvPolynomial (RepVar d) R :=
  ∑ σ : ∀ b, Equiv.Perm (Fin (d (D.sourceVertex b))),
    ∑ τ : ∀ b, Equiv.Perm (Fin (d (D.targetVertex b))),
      ((∏ b, (((Equiv.Perm.sign (σ b) : ℤ) : MvPolynomial (RepVar d) R))) *
        (∏ b, (((Equiv.Perm.sign (τ b) : ℤ) : MvPolynomial (RepVar d) R)))) *
        ∏ s, universalPathMatrix d (D.path s)
          (τ (D.target s) (PathStrandData.targetLeg d D s))
          (σ (D.source s) (PathStrandData.sourceLeg d D s))

/-- The exact A4 determinant coefficient in the specified local bracket orders.
There is no factorial and no additional global matching sign. -/
theorem coeff_det_taggedPathMatrix_ordered :
    (Matrix.det (taggedPathMatrix (R := R) d D)).coeff (squarefreeExponent S) =
      orderedPathContraction d D := by
  classical
  rw [coeff_det_taggedPathMatrix]
  unfold pathDeterminantContraction blockAlternatingContraction
  rw [sum_sourceStrandPermutations]
  unfold orderedPathContraction
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sum_targetStrandPermutations]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [sign_sourceStrandPermutation, sign_targetStrandPermutation]
  simp only [Units.coe_prod, Int.cast_prod]
  congr 1
  exact Finset.prod_congr rfl fun s _ ↦ pathStrandMatrices_permuted d D σ τ s

/-- The ordered local contraction and the intrinsic block contraction agree exactly. -/
theorem orderedPathContraction_eq_intrinsic :
    orderedPathContraction (R := R) d D = pathDeterminantContraction d D := by
  rw [← coeff_det_taggedPathMatrix_ordered, coeff_det_taggedPathMatrix]

/-- The literal ordered path contraction lies in the span of scalar path determinants. -/
theorem orderedPathContraction_mem_span {k : Type*} [Field k] [Infinite k] :
    orderedPathContraction (R := k) d D ∈ pathDeterminantSpan (k := k) d D := by
  rw [orderedPathContraction_eq_intrinsic]
  exact pathDeterminantContraction_mem_span d D

end Quiver.RepSpace.Spanning
