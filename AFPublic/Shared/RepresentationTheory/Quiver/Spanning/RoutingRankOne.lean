/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPaths
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices

/-!
# Exact rank-one contraction along directed routing chains

## Main declarations

* `RoutingChain.pairProduct`
* `RoutingChain.matrixPathValue_rankOne`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {Q L T B K : Type*} [Quiver Q] [CommRing K] {E : (L ⊕ B) ≃ (T ⊕ B)}

/-- The internal pairings met by a routing chain, each with its literal scalar factor. -/
def RoutingChain.pairProduct (pair : B → K) {x y} (P : RoutingChain E x y) : K := by
  induction P with
  | single h => exact 1
  | @cons x b y h _ ih => exact pair b * ih

/-- Rank-one matrix contraction along a route gives the endpoint outer product times
exactly the internal pairings, without any normalization or additional scalar. -/
theorem RoutingChain.matrixPathValue_rankOne (d : Q → ℕ)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) K)
    (source : L → Q) (target : T → Q) (internal : B → Q)
    (edge : ∀ x, Path (Sum.elim source internal x) (Sum.elim target internal (E x)))
    (v : ∀ x : L ⊕ B, Fin (d (Sum.elim source internal x)) → K)
    (w : ∀ y : T ⊕ B, Fin (d (Sum.elim target internal y)) → K)
    (hA : ∀ x, matrixPathValue d A (edge x) = Matrix.vecMulVec (w (E x)) (v x))
    {x y} (P : RoutingChain E x y) :
    matrixPathValue d A (P.path source target internal edge) =
      P.pairProduct (fun b ↦ ∑ s, v (Sum.inr b) s * w (Sum.inr b) s) •
        Matrix.vecMulVec (w y) (v x) := by
  let pair : B → K := fun b ↦ ∑ s, v (Sum.inr b) s * w (Sum.inr b) s
  have he (x : L ⊕ B) (y : T ⊕ B) (h : E x = y) :
      matrixPathValue d A (h ▸ edge x) = Matrix.vecMulVec (w y) (v x) := by
    cases h
    exact hA x
  change matrixPathValue d A (P.path source target internal edge) =
    P.pairProduct pair • Matrix.vecMulVec (w y) (v x)
  induction P with
  | @single x y h =>
    change matrixPathValue d A (h ▸ edge x) = (1 : K) • Matrix.vecMulVec (w y) (v x)
    rw [one_smul]
    exact he x y h
  | @cons x b y h tail ih =>
    change matrixPathValue d A ((h ▸ edge x).comp (tail.path source target internal edge)) =
      (pair b * tail.pairProduct pair) • Matrix.vecMulVec (w y) (v x)
    erw [matrixPathValue_comp d A, ih, he x (Sum.inr b) h]
    funext r c
    change (∑ s, (tail.pairProduct pair * (w y r * v (Sum.inr b) s)) *
      (w (Sum.inr b) s * v x c)) = (pair b * tail.pairProduct pair) * (w y r * v x c)
    calc
      _ = ∑ s, (v (Sum.inr b) s * w (Sum.inr b) s) *
          (tail.pairProduct pair * w y r * v x c) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      _ = (∑ s, v (Sum.inr b) s * w (Sum.inr b) s) *
          (tail.pairProduct pair * w y r * v x c) := (Finset.sum_mul ..).symm
      _ = _ := by dsimp [pair]; ring

end Quiver.RepSpace.Spanning
