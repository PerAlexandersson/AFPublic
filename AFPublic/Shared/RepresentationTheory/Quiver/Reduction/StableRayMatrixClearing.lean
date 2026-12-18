/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBlockMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters

/-! # Clearing denominators of covariant Schofield matrices -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open MvPolynomial

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- Clearing a common power of the Schofield determinant preserves covariance up to the
corresponding character power. Scalar normalization preserves the value at the base point. -/
theorem exists_polynomial_covariant_matrix {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (hs : schofieldDet τ A B ≠ 0)
    (T : Module.End k (∀ i : Q, Fin (b i) → k))
    (M : Matrix (VertexCopy b) (VertexCopy b) (SchofieldPrincipalRing τ A))
    (hB : M.map (principalEval (schofieldPolyRight τ A) (arrowCoords b b k B)
      (by rwa [eval_schofieldPolyRight])) = totalVertexMatrix k b T)
    (hCov : ∀ (W : CoordRep k Q b) (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
      (h : schofieldDet τ A W ≠ 0) (h' : schofieldDet τ A (g • W) ≠ 0)
      (x : ∀ i : Q, Fin (b i) → k),
      (totalVertexMatrix k b).symm (M.map (principalEval (schofieldPolyRight τ A)
        (arrowCoords b b k (g • W)) (by rwa [eval_schofieldPolyRight])))
        (fun i ↦ g i (x i)) =
      fun i ↦ g i ((totalVertexMatrix k b).symm (M.map (principalEval
        (schofieldPolyRight τ A) (arrowCoords b b k W) (by rwa [eval_schofieldPolyRight]))) x i)) :
    ∃ (n : ℕ) (P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) k)),
      P.map (eval (arrowCoords b b k B)) = totalVertexMatrix k b T ∧
      ∀ (W : CoordRep k Q b) (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
        (x : ∀ i : Q, Fin (b i) → k),
        (totalVertexMatrix k b).symm (P.map (eval (arrowCoords b b k (g • W))))
          (fun i ↦ g i (x i)) =
        fun i ↦ (χ_right a g ^ n) •
          g i ((totalVertexMatrix k b).symm (P.map (eval (arrowCoords b b k W))) x i) := by
  let s := schofieldPolyRight τ A
  let d := schofieldDet τ A
  let e (W : CoordRep k Q b) := eval (arrowCoords b b k W)
  have he (W : CoordRep k Q b) : e W s = d W := eval_schofieldPolyRight τ A W
  let E (W : CoordRep k Q b) (h : d W ≠ 0) :=
    principalEval s (arrowCoords b b k W) (by
      change e W s ≠ 0
      rw [he W]
      exact h)
  obtain ⟨n, p, _, hp⟩ := exists_common_principal_denominator s
    (fun ij : VertexCopy b × VertexCopy b ↦ M ij.1 ij.2)
  let c : k := (d B ^ (n + 1))⁻¹
  let P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) k) :=
    fun i j ↦ C c * (s * p (i, j))
  have hP (W : CoordRep k Q b) (h : d W ≠ 0) :
      P.map (e W) = (c * d W ^ (n + 1)) • M.map (E W h) := by
    ext i j
    have hnum := congrArg (E W h) (hp (i, j))
    simp only [E, map_mul, map_pow, principalEval_algebraMap] at hnum
    change e W (p (i, j)) = e W s ^ n * E W h (M i j) at hnum
    rw [he] at hnum
    change e W (C c * (s * p (i, j))) = (c * d W ^ (n + 1)) * E W h (M i j)
    rw [map_mul, map_mul, show e W (C c) = c from eval_C c, he, hnum,
      pow_succ', mul_assoc, mul_assoc]
  have hzero (W : CoordRep k Q b) (h : d W = 0) : P.map (e W) = 0 := by
    ext i j
    change e W (C c * (s * p (i, j))) = 0
    rw [map_mul, map_mul, he, h, zero_mul, mul_zero]
  refine ⟨n + 1, P, ?_, ?_⟩
  · change P.map (e B) = _
    rw [hP B hs, show c * d B ^ (n + 1) = 1 from inv_mul_cancel₀ (pow_ne_zero _ hs), one_smul]
    exact hB
  · intro W g x
    change (totalVertexMatrix k b).symm (P.map (e (g • W))) (fun i ↦ g i (x i)) =
      fun i ↦ (χ_right a g ^ (n + 1)) •
        g i ((totalVertexMatrix k b).symm (P.map (e W)) x i)
    have hdet : d (g • W) = χ_right a g * d W := schofieldDet_smul_right τ g A W
    by_cases hw : d W = 0
    · have hgw : d (g • W) = 0 := by rw [hdet, hw, mul_zero]
      rw [hzero W hw, hzero (g • W) hgw]
      funext i
      simp
    · have hgw : d (g • W) ≠ 0 := by
        rw [hdet]
        exact mul_ne_zero (Units.ne_zero _) hw
      rw [hP W hw, hP (g • W) hgw, map_smul, map_smul]
      funext i
      simp only [LinearMap.smul_apply, Pi.smul_apply, map_smul]
      have hi := congrFun (hCov W g hw hgw x) i
      change (totalVertexMatrix k b).symm (M.map (E (g • W) hgw))
        (fun i ↦ g i (x i)) i = g i ((totalVertexMatrix k b).symm (M.map (E W hw)) x i) at hi
      rw [hi, hdet, mul_pow, smul_smul, mul_left_comm c]

end Quiver.RepSpace.Reduction
