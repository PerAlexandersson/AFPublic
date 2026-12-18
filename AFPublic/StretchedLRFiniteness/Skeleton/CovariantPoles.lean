/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.TraceGeneration
public import AFPublic.StretchedLRFiniteness.Skeleton.CovariantAlgebra
public import AFPublic.StretchedLRFiniteness.Skeleton.CovariantAdjugate
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayComponents
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Covariant generation by singular source blocks -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- A nonzero determinant chart makes the spaces of values increasing. -/
theorem monotone_covariantValues (τ : AIdx a b ≃ VIdx a b) {A : CoordRep ℂ Q.Vertex a}
    {B : CoordRep ℂ Q.Vertex b} (ha : schofieldDet τ A B ≠ 0) :
    Monotone (covariantValues a B) := by
  apply monotone_nat_of_le_succ
  intro n T h
  exact CovariantValue.succ τ ha h

/-- At one stable target a squarefree determinant with at most `r`
source components yields all matrix values in twist `2r + 1`. -/
theorem covariantValues_eq_top_of_components (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep ℂ Q.Vertex a) (B : CoordRep ℂ Q.Vertex b)
    (ha : schofieldDet τ A B ≠ 0) (hB : IsDimensionStable (leftEulerWeight a) B)
    (hs : Sincere a) (hsq : Squarefree (schofieldPolyLeft τ B))
    {r : ℕ} (f : Fin r → MvPolynomial (RepVar a) ℂ) (hf : ∀ i, Irreducible (f i))
    (hc : ∀ U : CoordRep ℂ Q.Vertex a, schofieldDet τ U B = 0 ↔
      ∃ i, eval (arrowCoords a a ℂ U) (f i) = 0) :
    covariantValues a B (2 * r + 1) = ⊤ := by
  classical
  simpa only [Fintype.card_fin] using eq_top_of_source_components τ A B ha hB Q.height
    (fun i j e => Q.increasing i j ⟨e⟩) hs hsq f hf hc (covariantValues a B)
    (monotone_covariantValues τ ha) (CovariantValue.one a B)
    (fun _ _ _ h _ g => CovariantValue.mul h g) (CovariantValue.vertex a B)
    (CovariantValue.arrow a B) (fun U _ => CovariantValue.adjugate τ U B)

end StretchedLRFiniteness.Skeleton
