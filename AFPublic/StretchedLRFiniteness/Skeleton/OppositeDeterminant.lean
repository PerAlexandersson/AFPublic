/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt

/-!
# Transport of the determinant to the opposite quiver

Reversing the arrows transposes their coordinate matrices and exchanges the two
representations. The universal determinant changes by a coordinate renaming and a fixed
sign, preserving both its zero set and its irreducibility.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial
open Quiver.RepSpace.Reduction (oppositeRepVarEquiv transposeCoordMap)

private theorem eval_determinant_coords {Q : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {s t : Q → ℕ} (τ : AIdx s t ≃ VIdx s t)
    (A : CoordRep ℂ Q s) (B : CoordRep ℂ Q t) :
    eval (coords A B) (determinantPolynomial τ) = schofieldDet τ A B := by
  rw [schofieldDet_eq_aeval, determinantPolynomial, MvPolynomial.eval_map]
  rfl

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "opVars" =>
  Equiv.trans (Equiv.sumCongr (oppositeRepVarEquiv s) (oppositeRepVarEquiv t)) (Equiv.sumComm _ _)

theorem eval_opposite_determinant (τ : AIdx s t ≃ VIdx s t)
    (x : RepVar s ⊕ RepVar t → ℂ) :
    eval (x ∘ Equiv.symm opVars) (determinantPolynomial (Reduction.oppositeSchofieldIndex τ)) =
      (-1 : ℂ) ^ Fintype.card (AIdx s t) * eval x (determinantPolynomial τ) := by
  let pair := (pairCoordsEquiv s t ℂ).symm x
  let A := pair.1
  let B := pair.2
  have hcoords : coords A B = x := coords_pairCoordsEquiv_symm x
  have hforward : coords (Reduction.opCoordRep B) (Reduction.opCoordRep A) ∘ opVars =
      coords A B := by
    funext i
    rcases i with i | i <;>
      simp [coords, oppositeRepVarEquiv, Reduction.opCoordRep, transposeCoordMap, arrowCoords]
    all_goals rfl
  have hop : coords (Reduction.opCoordRep B) (Reduction.opCoordRep A) =
      x ∘ Equiv.symm opVars := by
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, hcoords] using
      congrFun hforward (Equiv.symm opVars i)
  rw [← hop, ← hcoords, eval_determinant_coords, eval_determinant_coords,
    Reduction.schofieldDet_opCoordRep]

/-- Reversing the representations preserves the vanishing of the determinant on coordinates. -/
theorem eval_opposite_determinant_zero_iff (τ : AIdx s t ≃ VIdx s t)
    (x : RepVar s ⊕ RepVar t → ℂ) :
    eval (x ∘ Equiv.symm opVars)
      (determinantPolynomial (Reduction.oppositeSchofieldIndex τ)) = 0 ↔
      eval x (determinantPolynomial τ) = 0 := by
  rw [eval_opposite_determinant]
  have hsign : (-1 : ℂ) ^ Fintype.card (AIdx s t) ≠ 0 := by simp
  simp only [mul_eq_zero, hsign, false_or]

/-- Irreducibility of the universal determinant is preserved by passing to the opposite quiver. -/
theorem irreducible_opposite_determinant (τ : AIdx s t ≃ VIdx s t)
    (h : Irreducible (determinantPolynomial τ)) :
    Irreducible (determinantPolynomial (Reduction.oppositeSchofieldIndex τ)) := by
  let e := renameEquiv ℂ opVars
  let sign : ℂ := (-1 : ℂ) ^ Fintype.card (AIdx s t)
  have hpoly : determinantPolynomial (Reduction.oppositeSchofieldIndex τ) =
      C sign * e (determinantPolynomial τ) := by
    apply MvPolynomial.funext
    intro y
    have he := eval_opposite_determinant τ (y ∘ opVars)
    have hy : (y ∘ opVars) ∘ Equiv.symm opVars = y := by
      funext i
      simp
    rw [hy] at he
    change eval y _ = eval y (C sign * rename opVars (determinantPolynomial τ))
    rwa [map_mul, eval_C, eval_rename]
  rw [hpoly]
  refine (irreducible_isUnit_mul ?_).mpr ((MulEquiv.irreducible_iff e).mpr h)
  exact (show sign ≠ 0 by simp [sign]).isUnit.map C

end StretchedLRFiniteness.Skeleton
