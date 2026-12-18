/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Exact determinant comparison from polynomial cokernels

## Main declarations

* `associated_det_of_coker_equiv`
* `det_eq_const_unit_mul_of_coker_equiv`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
Uses `TauCeti/RingTheory/FittingIdeal/Determinant.lean` at commit d91980bd.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

/-- Isomorphic square-matrix cokernels have associated determinants, including multiplicities.
Uses Tau Ceti d91980bd, `RingTheory/FittingIdeal/Determinant.lean`, via the zeroth Fitting ideal. -/
theorem associated_det_of_coker_equiv {R S T : Type*} [CommRing R] [IsDomain R]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (M : Matrix S S R) (N : Matrix T T R)
    (e : ((S → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R]
      ((T → R) ⧸ LinearMap.range N.mulVecLin)) : Associated (Matrix.det M) (Matrix.det N) := by
  have h := TauCeti.fittingIdeal_congr e 0
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det,
    Matrix.fittingIdeal_coker_zero_eq_span_det] at h
  exact Ideal.span_singleton_eq_span_singleton.mp h

/-- Every polynomial unit in the exact determinant comparison is a constant field unit. -/
theorem exists_const_unit_mul_of_associated {k σ : Type*} [Field k]
    {P Q : MvPolynomial σ k} (h : Associated P Q) :
    ∃ u : kˣ, P = MvPolynomial.C (u : k) * Q := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨r, hr, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨v, hv⟩ := hr
  refine ⟨v, ?_⟩
  rw [← hu, he, ← hv]
  exact mul_comm _ _

/-- A polynomial cokernel comparison yields the required CONSTANT-unit equality of determinants. -/
theorem det_eq_const_unit_mul_of_coker_equiv {k σ S T : Type*} [Field k]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (M : Matrix S S (MvPolynomial σ k)) (N : Matrix T T (MvPolynomial σ k))
    (e : ((S → MvPolynomial σ k) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[MvPolynomial σ k]
      ((T → MvPolynomial σ k) ⧸ LinearMap.range N.mulVecLin)) :
    ∃ u : kˣ, Matrix.det M = MvPolynomial.C (u : k) * Matrix.det N :=
  exists_const_unit_mul_of_associated (associated_det_of_coker_equiv M N e)

end Quiver.RepSpace.Spanning
