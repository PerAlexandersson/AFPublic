/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
import Mathlib.Tactic

/-!
# Gauge transport of actual specialized path matrices

## Main declarations

* `pathStrandMatrices_gauge`
* `specializedPathMatrix_gauge`

Worksheet A5, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q S I J : Type*} [Field k] [Quiver Q] (a : Q → ℕ) (D : PathStrandData a S I J)
variable [DecidableEq I] [DecidableEq J]

/-- The source gauge in the path matrix's actual total coordinate order. -/
def pathSourceGauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) :
    Matrix S S (MvPolynomial (RepVar a) k) :=
  coordinateBlockGauge (fun b ↦ a (D.sourceVertex b))
    (PathStrandData.sourceCoordinateEquiv a D)
    (fun b ↦ (U (D.sourceVertex b)).val.map C)

/-- The target gauge in the path matrix's actual total coordinate order. -/
def pathTargetGauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) :
    Matrix S S (MvPolynomial (RepVar a) k) :=
  coordinateBlockGauge (fun b ↦ a (D.targetVertex b))
    (PathStrandData.targetCoordinateEquiv a D)
    (fun b ↦ (U (D.targetVertex b)).val.map C)

omit [DecidableEq I] [DecidableEq J] in
/-- The frozen strand matrix is the literal rectangular block embedding in its coordinate orders. -/
theorem pathStrandMatrices_eq_embed (s : S) :
    pathStrandMatrices (R := k) a D s =
      (sigmaBlockEmbed (fun b ↦ a (D.sourceVertex b)) (fun b ↦ a (D.targetVertex b))
        (D.source s) (D.target s) (universalPathMatrix a (D.path s))).submatrix
        (PathStrandData.targetCoordinateEquiv a D)
        (PathStrandData.sourceCoordinateEquiv a D) := rfl

variable [Fintype S] [Finite I] [Finite J]

/-- The actual inverse quiver gauge on one embedded path has its two expected block gauges. -/
theorem pathStrandMatrices_gauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) (s : S) :
    (pathStrandMatrices (R := k) a D s).map (matrixGaugePullback U) =
      pathTargetGauge a D (fun i ↦ (U i)⁻¹) * pathStrandMatrices a D s *
        pathSourceGauge a D U := by
  let n := fun b ↦ a (D.sourceVertex b)
  let m := fun b ↦ a (D.targetVertex b)
  let eS := PathStrandData.sourceCoordinateEquiv a D
  let eT := PathStrandData.targetCoordinateEquiv a D
  let P := universalPathMatrix (R := k) a (D.path s)
  let A := fun b ↦ (U (D.sourceVertex b)).val.map (C : k →+* MvPolynomial (RepVar a) k)
  let B := fun b ↦ ((U (D.targetVertex b))⁻¹).val.map
    (C : k →+* MvPolynomial (RepVar a) k)
  have he := pathStrandMatrices_eq_embed (k := k) a D s
  rw [he]
  change ((sigmaBlockEmbed n m (D.source s) (D.target s) P).map
    (matrixGaugePullback U).toRingHom).submatrix eT eS = _
  rw [sigmaBlockEmbed_map]
  have hp : P.map (matrixGaugePullback U).toRingHom = B (D.target s) * P * A (D.source s) :=
    universalPathMatrix_gauge a U (D.path s)
  rw [hp]
  exact (coordinateBlockGauge_mul_embed n m eS eT (D.source s) (D.target s) P A B).symm

omit [Finite I] [Finite J] [DecidableEq I] [DecidableEq J] in
/-- Scalar specialization is the sum of the literal scalar multiples of embedded paths. -/
theorem specializedPathMatrix_eq_sum (c : S → k) :
    specializedPathMatrix a D c =
      ∑ s, (C (c s) : MvPolynomial (RepVar a) k) • pathStrandMatrices a D s := by
  funext r t
  change (∑ s, C (c s) * pathStrandMatrices a D s r t) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Scalar specialization commutes with the ACTUAL inverse gauge on the original quiver. -/
theorem specializedPathMatrix_gauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k)
    (c : S → k) :
    (specializedPathMatrix a D c).map (matrixGaugePullback U) =
      pathTargetGauge a D (fun i ↦ (U i)⁻¹) * specializedPathMatrix a D c *
        pathSourceGauge a D U := by
  have hC (z : k) : matrixGaugePullback U (C z) = C z := (matrixGaugePullback U).commutes z
  rw [specializedPathMatrix_eq_sum]
  calc
    _ = ∑ s, (C (c s) : MvPolynomial (RepVar a) k) •
        (pathStrandMatrices a D s).map (matrixGaugePullback U) := by
      funext r t
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, map_sum, map_mul, hC]
    _ = ∑ s, (C (c s) : MvPolynomial (RepVar a) k) •
        (pathTargetGauge a D (fun i ↦ (U i)⁻¹) * pathStrandMatrices a D s *
          pathSourceGauge a D U) := by simp_rw [pathStrandMatrices_gauge]
    _ = _ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Quiver.RepSpace.Spanning
