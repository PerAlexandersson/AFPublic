/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RingTheory.MvPolynomial.ArrowEuler

/-! # The Euler operator on graph-chart coordinates -/

namespace Quiver.RepSpace

open MvPolynomial

private theorem arrowEuler_matrix_mul {k σ ι κ μ : Type} [Field k] [Fintype σ] [Fintype κ]
    (w : σ → ℕ) (M : Matrix ι κ (MvPolynomial σ k)) (N : Matrix κ μ (MvPolynomial σ k)) :
    (M * N).map (arrowEuler w) = M.map (arrowEuler w) * N + M * N.map (arrowEuler w) := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    arrowEuler_mul, Finset.sum_add_distrib]

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Every graph-chart output has weight one when the graph coordinates have weight zero
and the arrow coordinates have weight one. -/
public theorem chartPoly_euler (a b : Q → ℕ) (k : Type) [Field k] (j : RepVar (a + b)) :
    arrowEuler (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (chartPoly a b k j) = chartPoly a b k j := by
  let w : ChartVar a b → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let D : MvPolynomial (ChartVar a b) k →ₗ[k] MvPolynomial (ChartVar a b) k := arrowEuler w
  let p := chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) k)
  have hC (i : Q) : (p.C i).map D = 0 := by
    ext r s : 1
    change D (X (.inl ⟨i, r, s⟩)) = 0
    simp [D, w, arrowEuler_X]
  have hA (i j : Q) (h : i ⟶ j) : (p.A i j h).map D = p.A i j h := by
    ext r s : 1
    change D (X (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩))) = X _
    simp [D, w, arrowEuler_X]
  have hB (i j : Q) (h : i ⟶ j) : (p.B i j h).map D = p.B i j h := by
    ext r s : 1
    change D (X (.inr (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩)))) = X _
    simp [D, w, arrowEuler_X]
  have hX (i j : Q) (h : i ⟶ j) : (p.X i j h).map D = p.X i j h := by
    ext r s : 1
    change D (X (.inr (.inr (.inr ⟨⟨i, j, h⟩, r, s⟩)))) = X _
    simp [D, w, arrowEuler_X]
  have hmul {ι κ μ : Type} [Fintype κ]
      (M : Matrix ι κ (MvPolynomial (ChartVar a b) k))
      (N : Matrix κ μ (MvPolynomial (ChartVar a b) k)) :
      (M * N).map D = M.map D * N + M * N.map D := arrowEuler_matrix_mul w M N
  have hblock (i j : Q) (h : i ⟶ j) : (chartBlock p i j h).map D = chartBlock p i j h := by
    simp only [chartBlock, Matrix.fromBlocks_map, Matrix.map_sub D (map_sub D),
      Matrix.map_add D (map_add D), hmul, hC, hA, hB, hX, Matrix.zero_mul, zero_add,
      Matrix.mul_zero, add_zero]
  rcases j with ⟨⟨i, j, h⟩, r, s⟩
  exact congrFun (congrFun (hblock i j h) (finSumFinEquiv.symm r)) (finSumFinEquiv.symm s)

end Quiver.RepSpace
