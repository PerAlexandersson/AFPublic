/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson, Claude Sonnet 5.5
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors

/-! # Generic rank of a polynomial matrix -/

namespace Matrix

variable {m n σ K : Type*} [Field K] [Fintype n]

/-- The rank of a polynomial matrix over the fraction field of its coefficient ring. -/
@[expose] public noncomputable def genericRank (A : Matrix m n (MvPolynomial σ K)) : ℕ :=
  (A.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).rank

private theorem det_submatrix_map {m n : Type*} {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix m n R) (r : Fin p ↪ m) (c : Fin p ↪ n) :
    ((A.map f).submatrix r c).det = f ((A.submatrix r c).det) := by
  rw [f.map_det]
  rfl

variable [Finite m]

/-- A nonzero evaluated minor forces a nonzero polynomial minor, so specialization
cannot increase rank. -/
public theorem rank_map_eval_le_genericRank (A : Matrix m n (MvPolynomial σ K)) (x : σ → K) :
    (A.map (MvPolynomial.eval x)).rank ≤ A.genericRank := by
  obtain ⟨r, c, hrc⟩ := (le_rank_iff_exists_det_submatrix_ne_zero
    (A := A.map (MvPolynomial.eval x))).1 le_rfl
  refine le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨r, c, ?_⟩
  rw [det_submatrix_map] at hrc ⊢
  intro h0
  apply hrc
  have h1 : (A.submatrix r c).det = 0 :=
    (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
      (a₁ := (A.submatrix r c).det) (a₂ := 0) (by rw [h0, map_zero])
  rw [h1, map_zero]

/-- The rank of a polynomial matrix equals its generic rank at a generic point. -/
public theorem generically_rank_map_eval_eq_genericRank (A : Matrix m n (MvPolynomial σ K)) :
    MvPolynomial.Generically K fun x : σ → K =>
      (A.map (MvPolynomial.eval x)).rank = A.genericRank := by
  obtain ⟨r, c, hrc⟩ := (le_rank_iff_exists_det_submatrix_ne_zero
    (A := A.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))).1
    (le_refl A.genericRank)
  rw [det_submatrix_map] at hrc
  have hD : (A.submatrix r c).det ≠ 0 := fun h0 => hrc (by rw [h0, map_zero])
  refine ⟨(A.submatrix r c).det, hD, fun x hx => le_antisymm
    (rank_map_eval_le_genericRank A x)
    (le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨r, c, ?_⟩)⟩
  rw [det_submatrix_map]
  exact hx

end Matrix
