/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.BorderDerivative
import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialResolvent
import Mathlib.Tactic

/-! # Two constant pivots in a connecting determinant -/

public section

namespace Matrix

open Polynomial

variable {R S : Type*} [CommRing R] {n : ℕ}

/-- The first-order determinant depends only on the derivative of its zero column. -/
theorem coeff_one_det_of_zero_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) (j : ι) (hzero : ∀ i, (A i j).coeff 0 = 0) :
    A.det.coeff 1 = ((A.map Polynomial.constantCoeff).updateCol j
      (fun i => (A i j).coeff 1)).det := by
  have hd : derivative A.det =
      ∑ c, (A.updateCol c (fun i => derivative (A i c))).det := by
    rw [PolynomialResolvent.derivative_det_eq_trace]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have hc := congrArg (Polynomial.constantCoeff : Polynomial R →+* R) hd
  have hentry (p : Polynomial R) : Polynomial.constantCoeff (derivative p) = p.coeff 1 := by
    simp [Polynomial.coeff_derivative]
  have hmap (c : ι) :
      (A.updateCol c (fun i => derivative (A i c))).map Polynomial.constantCoeff =
        (A.map Polynomial.constantCoeff).updateCol c (fun i => (A i c).coeff 1) := by
    apply Matrix.ext
    intro i l
    by_cases hl : l = c <;> simp [hl, hentry]
  have hdet (c : ι) : Polynomial.constantCoeff
      (A.updateCol c (fun i => derivative (A i c))).det =
        ((A.map Polynomial.constantCoeff).updateCol c (fun i => (A i c).coeff 1)).det := by
    have he := Polynomial.constantCoeff.map_det
      (A.updateCol c (fun i => derivative (A i c)))
    rw [show Polynomial.constantCoeff.mapMatrix
        (A.updateCol c (fun i => derivative (A i c))) =
          (A.updateCol c (fun i => derivative (A i c))).map Polynomial.constantCoeff from rfl,
      hmap] at he
    exact he
  simp only [map_sum, hdet, hentry] at hc
  rw [hc]
  apply Finset.sum_eq_single j
  · intro c _ hc
    apply det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.updateCol_ne hc.symm]
    exact hzero i
  · simp

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The actual two-pivot shape after constant diagonal splittings. The extension
blocks `L` and `C` are arbitrary; no extension coordinate is specialized. -/
@[expose] def connectingPivotMatrix (M : Matrix (Fin (n + 1)) (Fin n) R)
    (v : Fin (n + 1) → R) (C : Matrix I (Fin (n + 1)) R)
    (L : Matrix (Fin (n + 1) ⊕ I) J R) :
    Matrix ((Fin (n + 1) ⊕ I) ⊕ J) ((Fin (n + 1) ⊕ I) ⊕ J) R :=
  fromBlocks (fromBlocks (borderColumn M v) 0 C 1) L 0 1

/-- Both regular determinants are one, independently of every extension block. -/
theorem det_connectingPivotMatrix (M : Matrix (Fin (n + 1)) (Fin n) R)
    (v : Fin (n + 1) → R) (C : Matrix I (Fin (n + 1)) R)
    (L : Matrix (Fin (n + 1) ⊕ I) J R) :
    (connectingPivotMatrix M v C L).det = (borderColumn M v).det := by
  simp [connectingPivotMatrix]

/-- The pivot rows have no contribution when the quotient component of the
kernel-column derivative is zero. All other column derivatives are unrestricted. -/
theorem coeff_one_det_connecting_pivots
    (A : Matrix ((Fin (n + 1) ⊕ I) ⊕ J) ((Fin (n + 1) ⊕ I) ⊕ J) (Polynomial R))
    (M : Matrix (Fin (n + 1)) (Fin n) R)
    (C : Matrix I (Fin (n + 1)) R) (L : Matrix (Fin (n + 1) ⊕ I) J R)
    (hcentral : A.map Polynomial.constantCoeff = connectingPivotMatrix M 0 C L)
    (hC : ∀ i, C i 0 = 0)
    (hquot : ∀ j, (A (Sum.inr j) (Sum.inl (Sum.inl 0))).coeff 1 = 0) :
    A.det.coeff 1 = ∑ i,
      (A (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl 0))).coeff 1 *
        signedMaximalMinor M i := by
  let c : (Fin (n + 1) ⊕ I) ⊕ J := Sum.inl (Sum.inl 0)
  have hz : ∀ i, (A i c).coeff 0 = 0 := by
    intro i
    have he := congrFun (congrFun hcentral i) c
    change (A i c).coeff 0 = _ at he
    rw [he]
    rcases i with (i | i) | i <;> simp [connectingPivotMatrix, borderColumn, c, hC]
  rw [coeff_one_det_of_zero_column A c hz, hcentral]
  have he : (connectingPivotMatrix M 0 C L).updateCol c (fun i => (A i c).coeff 1) =
      connectingPivotMatrix M (fun i => (A (Sum.inl (Sum.inl i)) c).coeff 1)
        (C.updateCol 0 (fun i => (A (Sum.inl (Sum.inr i)) c).coeff 1)) L := by
    apply Matrix.ext
    intro i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j
    all_goals simp only [connectingPivotMatrix, c, Matrix.updateCol_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Sum.inl.injEq, Sum.inr_ne_inl, ite_false, ite_self,
      Matrix.zero_apply, hquot]
    · cases j using Fin.cases <;> simp [borderColumn]
  rw [he, det_connectingPivotMatrix, det_borderColumn]

end Matrix
