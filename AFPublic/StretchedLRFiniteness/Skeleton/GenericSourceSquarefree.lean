/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.IndependentSquarefree
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Squarefree source determinants at an independent target -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- The gcd-one source hypothesis suffices for squarefreeness at a
target with coordinates independent over the rationals. -/
theorem squarefree_of_independent_target (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hg : unitGcdOne a b) (hn : determinantPolynomial τ ≠ 0)
    (B : CoordRep ℂ Q.Vertex b) (hB : Function.Injective (aeval (R := ℚ) (arrowCoords b b ℂ B))) :
    Squarefree (schofieldPolyLeft τ B) := by
  have hspan := Reduction.source_span_of_sincere_acyclic Q.increasing (fun i => (ha i).ne')
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) a Q.increasing) τ
  have hf := source_evaluation_gcdOne_of_span τ hspan.symm hg
  rw [← specializeRight_determinantPolynomial]
  apply squarefree_specializeRight_of_independent (schofieldDetPoly a b τ) _ hB
  apply squarefree_genericRight_of_simple hn
  intro q hq hu hd
  have hdiv := (dvd_mul_right q q).trans hd
  apply mixedPrimeSimple_of_determinant_ne_zero τ hn hq ⟨hu, ?_⟩ hdiv hd
  have hflip : Irreducible (rename Sum.swap q) :=
    hq.map (renameEquiv ℂ (Equiv.sumComm _ _))
  apply not_isUnit_genericRight_of_gcdOne_flip hflip (map_dvd (rename Sum.swap) hdiv)
  rwa [rename_rename, show (Sum.swap ∘ Sum.swap : RepVar a ⊕ RepVar b → _) = id by
    funext x; cases x <;> rfl, rename_id]

end StretchedLRFiniteness.Skeleton
