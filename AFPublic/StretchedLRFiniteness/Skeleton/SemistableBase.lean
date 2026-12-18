/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CommonBaseBoundary
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.ResidualEuler
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentOpen
import Mathlib.Tactic

/-!
# Common bases on the semistable locus

For `local-extension-blocks-and-residues`, choose the auxiliary full source
in the open set giving all subquotient inequalities at once.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial Module

variable {p : Pair} (D : TestDecomposition p)
  {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
  {B : CoordRep k p.quiver.Vertex p.target}

omit [Algebra ℂ k] in
include D in
/-- The full source may be chosen independently over the target field at any
semistable point, provided the ambient extension has enough independent elements. -/
theorem exists_independent_source_of_semistable
    {L : Type} [Field L] [Infinite L] [Algebra L k]
    {x : RepVar p.source → k} (hx : AlgebraicIndependent L x)
    (hs : IsSemistable (leftEulerWeight p.source) B) :
    ∃ A : CoordRep k p.quiver.Vertex p.source,
      AlgebraicIndependent L (arrowCoords p.source p.source k A) ∧ SubquotientNonneg A B := by
  obtain ⟨y, hy, he⟩ :=
    (generically_subquotientNonneg_of_quotient_nonneg (k := k) p.source p.target
      ).exists_independent hx
  refine ⟨(arrowCoords _ _ k).symm y, by rwa [LinearEquiv.apply_symm_apply], he B ?_⟩
  intro S
  let d := fun v ↦ finrank k (S.carrier v)
  let e := fun v ↦ finrank k ((Fin (p.target v) → k) ⧸ S.carrier v)
  let θ := leftEulerWeight p.source
  have ht : weight θ p.target = 0 := by
    rw [weight_leftEulerWeight]
    exact eulerForm_eq_zero_of_schofieldIndex D.indexing
  have hd (v) : e v + d v = p.target v := by
    simpa [e, d] using (S.carrier v).finrank_quotient_add_finrank
  have hw : weight θ e + weight θ d = 0 := by
    rw [← ht]
    simp only [weight, ← Finset.sum_add_distrib, ← mul_add, ← Nat.cast_add, hd]
  have hS : weight θ d ≤ 0 := hs S
  have h : 0 ≤ weight θ e := by lia
  rw [weight_leftEulerWeight] at h
  simpa only [pairEuler, Module.finrank_fin_fun] using h

end StretchedLRFiniteness.Skeleton.TestDecomposition
