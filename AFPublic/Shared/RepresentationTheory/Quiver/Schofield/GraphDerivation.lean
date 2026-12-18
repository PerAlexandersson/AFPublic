/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-!
# Derivations along the graph-chart fibers

The graph, subrepresentation, and quotient velocities cancel in the chart map
when the graph velocity is a morphism between the diagonal representations.
-/

public section

namespace Derivation

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- Applying a derivation entrywise to a rectangular matrix product obeys the Leibniz rule. -/
theorem map_matrix_mul (D : Derivation k L L) {ι κ μ : Type} [Fintype κ]
    (M : Matrix ι κ L) (N : Matrix κ μ L) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm (N s j), add_comm]

end Derivation

namespace Quiver.RepSpace

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L]
  {a c : Q → ℕ}

/-- The chart coordinates are constant under a graph velocity given by a morphism,
with the corresponding changes in the diagonal blocks. -/
theorem derivation_chartMap_eq_zero (D : Derivation k L L) (x : ChartVar a c → L)
    (u : ∀ i, Matrix (Fin (c i)) (Fin (a i)) L) :
    let p := chartPtEquiv x
    (∀ i, (p.C i).map D = u i) →
    (∀ i j e, (p.A i j e).map D = p.X i j e * u i) →
    (∀ i j e, (p.B i j e).map D = -(u j * p.X i j e)) →
    (∀ i j e, (p.X i j e).map D = 0) →
    (∀ i j e, u j * p.A i j e = p.B i j e * u i) →
    ∀ t, D (chartMap x t) = 0 := by
  intro p hC hA hB hX hHom t
  rcases t with ⟨⟨i, j, e⟩, r, s⟩
  have hLL : (p.C j * p.A i j e - p.B i j e * p.C i - p.C j * p.X i j e * p.C i).map D =
      0 := by
    simp only [Matrix.map_sub D (map_sub D), D.map_matrix_mul, hC, hA, hB, hX,
      Matrix.mul_zero, add_zero, Matrix.neg_mul, ← Matrix.mul_assoc]
    rw [hHom]
    abel
  have hblock : (chartBlock p i j e).map D = 0 := by
    rw [chartBlock, Matrix.fromBlocks_map, hLL]
    simp only [Matrix.map_sub D (map_sub D), Matrix.map_add D (map_add D),
      D.map_matrix_mul, hC, hA, hB, hX, Matrix.zero_mul, zero_add, Matrix.mul_zero,
      add_zero, sub_self, neg_add_cancel, Matrix.fromBlocks_zero]
  exact congrFun (congrFun hblock (finSumFinEquiv.symm r)) (finSumFinEquiv.symm s)

end Quiver.RepSpace
