/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCovectorCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.InjectiveSurjectivity
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSums
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathGaugeMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient

/-!
# Hom of the fixed injective map is the transpose path matrix

## Main declarations

* `evaluatedPathMatrix_eq_sum`
* `pathInjectiveGamma_coordinates`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction Matrix MvPolynomial

variable {k Q S I J : Type} [Field k] [Quiver.{0} Q] (a : Q → ℕ)
  (D : PathStrandData a S I J)

/-- Root coordinates in the strand order of the path determinant. -/
def pathInjectiveHomCoordinates (v : I → Q) (e : S ≃ Σ b, Fin (a (v b)))
    (A : CoordRep k Q a) : homSpace A (pathInjectiveSum v) ≃ₗ[k] (S → k) :=
  (pathInjectiveSumHomEquiv v A).trans (pathRootCoordinateEquiv (fun b ↦ a (v b)) e)

/-- The frozen polynomial path matrix evaluated at actual rectangular arrow matrices. -/
def evaluatedPathMatrix [Fintype S] [DecidableEq S] (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k) : Matrix S S k :=
  (specializedPathMatrix a D c).map
    (eval₂Hom (RingHom.id k) (fun x : RepVar a ↦ A _ _ x.1.2.2 x.2.1 x.2.2))

variable [Fintype S] [DecidableEq S]

/-- Evaluation preserves the actual block embeddings and all strand coefficients. -/
theorem evaluatedPathMatrix_eq_sum (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k) :
    evaluatedPathMatrix a D c A = ∑ s, c s •
      (sigmaBlockEmbed (fun b ↦ a (D.sourceVertex b)) (fun b ↦ a (D.targetVertex b))
        (D.source s) (D.target s) (matrixPathValue a A (D.path s))).submatrix
        (PathStrandData.targetCoordinateEquiv a D)
        (PathStrandData.sourceCoordinateEquiv a D) := by
  have hp (s : S) : (pathStrandMatrices (R := k) a D s).map
      (eval₂Hom (RingHom.id k) (fun x : RepVar a ↦ A _ _ x.1.2.2 x.2.1 x.2.2)) =
      (sigmaBlockEmbed (fun b ↦ a (D.sourceVertex b)) (fun b ↦ a (D.targetVertex b))
        (D.source s) (D.target s) (matrixPathValue a A (D.path s))).submatrix
        (PathStrandData.targetCoordinateEquiv a D)
        (PathStrandData.sourceCoordinateEquiv a D) := by
    rw [pathStrandMatrices_eq_embed]
    change ((sigmaBlockEmbed (fun b ↦ a (D.sourceVertex b))
      (fun b ↦ a (D.targetVertex b)) (D.source s) (D.target s)
      (universalPathMatrix (R := k) a (D.path s))).map
      (eval₂Hom (RingHom.id k) (fun x : RepVar a ↦ A _ _ x.1.2.2 x.2.1 x.2.2))).submatrix
      (PathStrandData.targetCoordinateEquiv a D)
      (PathStrandData.sourceCoordinateEquiv a D) = _
    rw [sigmaBlockEmbed_map, universalPathMatrix_eval]
  funext r t
  simp only [evaluatedPathMatrix, Matrix.map_apply, specializedPathMatrix, map_sum,
    map_mul, eval₂Hom_C, RingHom.id_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (c s * ·) (congrFun (congrFun (hp s) r) t)

variable [DecidableEq I] [Finite I] [Finite J]

/-- A7.3 in the exact frozen coordinate orders: Hom(A,gamma) is the transpose of M(A). -/
theorem pathInjectiveGamma_coordinates (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k)
    (f : homSpace (fun x y e ↦ (A x y e).mulVecLin) (pathInjectiveSum D.targetVertex)) :
    pathInjectiveHomCoordinates a D.sourceVertex (PathStrandData.sourceCoordinateEquiv a D)
      (fun x y e ↦ (A x y e).mulVecLin)
      (postcomposeHom _ (pathInjectiveGamma D.sourceVertex D.targetVertex
        D.source D.target D.path c) f) =
      (evaluatedPathMatrix a D c A).transpose *ᵥ
        pathInjectiveHomCoordinates a D.targetVertex
          (PathStrandData.targetCoordinateEquiv a D) (fun x y e ↦ (A x y e).mulVecLin) f := by
  let ρ : CoordRep k Q a := fun x y e ↦ (A x y e).mulVecLin
  change pathRootCoordinateEquiv _ _
    (pathInjectiveSumHomEquiv _ ρ (homComp _ f)) = _
  have hr := pathInjectiveGamma_root D.sourceVertex D.targetVertex D.source D.target
    D.path c ρ f
  rw [hr, map_sum, evaluatedPathMatrix_eq_sum,
    Matrix.transpose_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, Matrix.transpose_smul, Matrix.smul_mulVec]
  apply congrArg (c s • ·)
  rw [pathAction_eq_matrixPathValue]
  exact pathRootCoordinateEquiv_single_comp _ _ _ _ _ _ _ _

end Quiver.RepSpace.Spanning
