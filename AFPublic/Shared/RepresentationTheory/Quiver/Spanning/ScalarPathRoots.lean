/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathGamma
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathComplex
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCovectorCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathGaugeMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient

/-!
# The actual universal Hom-kernel map is the frozen path-matrix transpose

## Main declarations

* `scalarPathGammaKernel_root`
* `scalarPathGammaKernel_coordinates`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {k Q I J S : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R]
variable (a : Q → ℕ) (v : I → Q) (w : J → Q)

/-- Root evaluation of a family of polynomial path cochains. -/
def pathCochainRootMap :
    (∀ b, PathVertexCochains (R := R) (fun x ↦ Fin (a x) → R) (v b)) →ₗ[R]
      (∀ b, (Fin (a (v b)) → R) →ₗ[R] R) where
  toFun F b := F b (v b) Path.nil
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Root evaluation preserves an individual summand. -/
theorem pathCochainRootMap_single [DecidableEq I] (b : I)
    (F : PathVertexCochains (R := R) (fun x ↦ Fin (a x) → R) (v b)) :
    pathCochainRootMap a v (Pi.single b F) = Pi.single b (F (v b) Path.nil) := by
  funext t
  by_cases h : t = b
  · subst t; simp [pathCochainRootMap]
  · simp [pathCochainRootMap, Pi.single_eq_of_ne h]

variable [DecidableEq I] [Finite I] [Finite J]
  [∀ x b, Finite (Path x (v b))] [∀ x b, Finite (Path x (w b))]

/-- Every scalar-extended Hom kernel element is its root transported by universal path matrices. -/
theorem scalarPathKernel_value
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (f : LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) w)))
    (b : J) {x : Q} (p : Path x (w b)) :
    scalarPathC0Equiv a w f.val b x p =
      (scalarPathKernelEquiv a w A f b).comp (matrixPathValue a A p).mulVecLin := by
  have hz : pathCochainDifferential (w b) (fun i j e ↦ (A i j e).mulVecLin)
      (scalarPathC0Equiv a w f.val b) = 0 := by
    rw [← scalarPathDifferential_equiv,
      show scalarHomDifferential A _ f.val = 0 from f.property, map_zero]
    rfl
  have h := pathCochainFill_root_differential (w b) (fun i j e ↦ (A i j e).mulVecLin)
    (scalarPathC0Equiv a w f.val b)
  rw [hz] at h
  have hp := congrFun (congrFun h x) p
  rw [pathCochainFill_zero_matrix] at hp
  exact hp.symm

/-- The actual map induced by gamma on the polynomial Hom kernels. -/
def scalarPathGammaKernel [Fintype S] (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R) :
    LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) w)) →ₗ[R]
      LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) v)) :=
  differentialKernelMap _ _
    (scalarHomPost0 (pathInjectiveGamma v w source target p c).val)
    (scalarHomPost1 (pathInjectiveGamma v w source target p c).val)
    (scalarHomDifferential_natural A (pathInjectiveGamma v w source target p c))

/-- The fixed scalar-extended gamma has exactly the weighted path-transport root action. -/
theorem scalarPathGammaKernel_root [Fintype S] (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (f : LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) w))) :
    scalarPathKernelEquiv a v A (scalarPathGammaKernel a v w source target p c A f) =
      ∑ s, algebraMap k R (c s) • Pi.single (source s)
        ((scalarPathKernelEquiv a w A f (target s)).comp
          (matrixPathValue a A (p s)).mulVecLin) := by
  change pathCochainRootMap a v
    (scalarPathC0Equiv a v (scalarHomPost0
      (pathInjectiveGamma v w source target p c).val f.val)) = _
  rw [scalarPathGammaCochains, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, pathCochainRootMap_single]
  apply congrArg (algebraMap k R (c s) • ·)
  apply congrArg (Pi.single (source s))
  change scalarPathC0Equiv a w f.val (target s) (v (source s)) (Path.nil.comp (p s)) = _
  rw [Path.nil_comp]
  exact scalarPathKernel_value a w A f (target s) (p s)

/-- Root coordinates of the actual polynomial Hom kernel, in a prescribed strand order. -/
def scalarPathKernelCoordinates (e : S ≃ Σ b, Fin (a (v b)))
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R) :
    LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) v)) ≃ₗ[R] (S → R) :=
  (scalarPathKernelEquiv a v A).trans (pathRootCoordinateEquiv (fun b ↦ a (v b)) e)

/-- The actual universal source arrow matrices, with a specific matrix type. -/
def universalSourceMatrices (i j : Q) (e : i ⟶ j) :
    Matrix (Fin (a j)) (Fin (a i)) (MvPolynomial (RepVar a) k) :=
  fun r c ↦ MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar a)

/-- The actual polynomial Hom map on kernels is the frozen path-matrix transpose,
in the frozen source and target strand orders, including every coefficient. -/
theorem scalarPathGammaKernel_coordinates [Fintype S]
    (D : PathStrandData a S I J)
    [∀ x b, Finite (Path x (D.sourceVertex b))]
    [∀ x b, Finite (Path x (D.targetVertex b))] (c : S → k)
    (f : LinearMap.ker (scalarHomDifferential (universalSourceMatrices (k := k) a)
      (pathInjectiveSum D.targetVertex))) :
    scalarPathKernelCoordinates a D.sourceVertex (PathStrandData.sourceCoordinateEquiv a D)
      (universalSourceMatrices a)
      (scalarPathGammaKernel a D.sourceVertex D.targetVertex D.source D.target D.path c
        (universalSourceMatrices a) f) =
      (specializedPathMatrix a D c).transpose.mulVec
        (scalarPathKernelCoordinates a D.targetVertex
          (PathStrandData.targetCoordinateEquiv a D) (universalSourceMatrices a) f) := by
  classical
  have hr := scalarPathGammaKernel_root a D.sourceVertex D.targetVertex D.source D.target
    D.path c (universalSourceMatrices (k := k) a) f
  change pathRootCoordinateEquiv _ _
    (scalarPathKernelEquiv _ _ _ (scalarPathGammaKernel _ _ _ _ _ _ _ _ f)) = _
  rw [hr, map_sum, specializedPathMatrix_eq_sum, Matrix.transpose_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, Matrix.transpose_smul, Matrix.smul_mulVec]
  apply congrArg (MvPolynomial.C (c s) • ·)
  have hP : matrixPathValue a (universalSourceMatrices (k := k) a) (D.path s) =
      universalPathMatrix (R := k) a (D.path s) := rfl
  rw [hP, pathStrandMatrices_eq_embed]
  exact pathRootCoordinateEquiv_single_comp
    (fun b ↦ a (D.sourceVertex b)) (fun b ↦ a (D.targetVertex b))
    (PathStrandData.sourceCoordinateEquiv a D) (PathStrandData.targetCoordinateEquiv a D)
    (D.source s) (D.target s) (universalPathMatrix (R := k) a (D.path s))
    (scalarPathKernelEquiv a D.targetVertex (universalSourceMatrices a) f)

end Quiver.RepSpace.Spanning
