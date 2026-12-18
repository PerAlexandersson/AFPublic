/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential

/-! # Blocks of the conjugated chart differential -/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type} [Quiver.{0} Q] {a b : Q → ℕ} {R : Type} [CommRing R]

private theorem conj_flatten_chartLinear (p w : ChartPt a b R) (i j : Q) (h : i ⟶ j) :
    chartConjugateOutput p (flattenBlocks (chartLinear p w)) i j h =
      fromBlocks (w.A i j h - p.X i j h * w.C i) (w.X i j h)
        (w.C j * p.A i j h - p.B i j h * w.C i) (w.B i j h + w.C j * p.X i j h) := by
  have he : unflattenBlocks (flattenBlocks (chartLinear p w)) = chartLinear p w :=
    flattenBlocks_injective (flattenBlocks_unflattenBlocks _)
  rw [chartConjugateOutput, he, conj_chartLinear]

/-- Up to sign, the lower block is the diagonal Hom differential of the graph direction. -/
theorem chartConjugateOutput_lower (p : ChartPt a b R) (w : ChartVar a b → R) (t : AIdx a b) :
    -(chartConjugateOutput p (flattenBlocks (chartLinear p (chartPtEquiv w)))
      t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2)) =
      matrixDifferential a b R p.A p.B (w ∘ Sum.inl) t := by
  rw [conj_flatten_chartLinear, fromBlocks_apply₂₁, Matrix.sub_apply, neg_sub]
  rfl

/-- The free arrow directions give exactly the three upper blocks after conjugation. -/
theorem chartConjugateOutput_free (p : ChartPt a b R)
    (v : RepVar a ⊕ (RepVar b ⊕ AIdx b a) → R) (i j : Q) (h : i ⟶ j) :
    let w : ChartPt a b R := chartPtEquiv (Sum.elim 0 v)
    chartConjugateOutput p (flattenBlocks (chartLinear p w)) i j h =
      fromBlocks (w.A i j h) (w.X i j h) 0 (w.B i j h) := by
  dsimp only
  rw [conj_flatten_chartLinear]
  have hw (l : Q) : (chartPtEquiv (Sum.elim (0 : VIdx a b → R) v)).C l = 0 := rfl
  simp only [hw, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]

end Quiver.RepSpace
