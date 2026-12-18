/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdMinorDescent
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # Independent maximal cofactors at a zero matrix fiber -/

public section

noncomputable section

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The extra column is placed first; the original column indices are retained. -/
@[expose] def borderColumn (M : Matrix (Fin (n + 1)) (Fin n) R) (v : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => Fin.cases (v i) (M i) j

/-- Signed maximal minors, with the sign from expansion along the first column. -/
@[expose] def signedMaximalMinor (M : Matrix (Fin (n + 1)) (Fin n) R)
    (i : Fin (n + 1)) : R := (-1) ^ i.val * (M.submatrix i.succAbove id).det

/-- Laplace expansion in the extra column. -/
theorem det_borderColumn (M : Matrix (Fin (n + 1)) (Fin n) R)
    (v : Fin (n + 1) → R) :
    (borderColumn M v).det = ∑ i, v i * signedMaximalMinor M i := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [borderColumn, Fin.cases_zero, signedMaximalMinor]
  change (-1) ^ i.val * v i * (M.submatrix i.succAbove id).det = _
  ring

/-- Gcd one of the signed row-deletion minors gives the all-row minor condition
used for Cramer descent; repeated rows cause no additional obligation. -/
theorem gcdOne_rowMinors_of_signedMaximalMinor
    (M : Matrix (Fin (n + 1)) (Fin n) R)
    (hgcd : ∀ a : R, (∀ i, a ∣ signedMaximalMinor M i) → IsUnit a) :
    ∀ a : R, (∀ row : Fin n → Fin (n + 1), a ∣ (M.submatrix row id).det) → IsUnit a :=
  fun a ha ↦ hgcd a fun i ↦ dvd_mul_of_dvd_right (ha i.succAbove) _

section Field

variable {K : Type*} [Field K]

/-- A vanishing bordered determinant places the extra vector in the column space
once the original columns are independent. -/
theorem mem_range_of_det_borderColumn_eq_zero
    (M : Matrix (Fin (n + 1)) (Fin n) K) (v : Fin (n + 1) → K)
    (hM : LinearIndependent K M.col) (hv : (borderColumn M v).det = 0) :
    v ∈ LinearMap.range M.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  by_contra hn
  have hi := linearIndependent_finCons.mpr ⟨hM, hn⟩
  have he : (borderColumn M v).col = Fin.cons v M.col := by
    funext j i
    cases j using Fin.cases <;> rfl
  rw [← he] at hi
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hi)
  exact hu.ne_zero hv

end Field

variable {k σ : Type*} [Field k]

/-- Gcd-one maximal minors force independent columns over the fraction field. -/
theorem linearIndependent_fraction_cols_of_gcdOne_minors
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    (hgcd : ∀ a : MvPolynomial σ k,
      (∀ row : Fin n → Fin (n + 1), a ∣ (M.submatrix row id).det) → IsUnit a) :
    LinearIndependent (FractionRing (MvPolynomial σ k))
      (M.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).col := by
  classical
  let R := MvPolynomial σ k
  let K := FractionRing R
  obtain ⟨row, hrow⟩ : ∃ row : Fin n → Fin (n + 1), (M.submatrix row id).det ≠ 0 := by
    by_contra! hn
    exact not_isUnit_zero (hgcd 0 (fun row => by rw [hn row]))
  have hd : ((M.map (algebraMap R K)).submatrix row id).det ≠ 0 := by
    have he : algebraMap R K (M.submatrix row id).det =
        ((M.map (algebraMap R K)).submatrix row id).det :=
      (algebraMap R K).map_det (M.submatrix row id)
    rw [← he]
    simpa only [map_zero] using (IsFractionRing.injective R K).ne hrow
  exact LinearIndependent.of_comp (LinearMap.funLeft K K row)
    (Matrix.linearIndependent_cols_of_det_ne_zero hd)

/-- Polynomial maximal cofactors are independent if they have no common nonunit
factor and the matrix vanishes at one rational point. Entries need not be linear. -/
theorem linearIndependent_signedMaximalMinor_of_gcdOne
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k)) (z : σ → k)
    (hzero : ∀ i j, MvPolynomial.eval z (M i j) = 0)
    (hgcd : ∀ a : MvPolynomial σ k,
      (∀ row : Fin n → Fin (n + 1), a ∣ (M.submatrix row id).det) → IsUnit a) :
    LinearIndependent k (signedMaximalMinor M) := by
  classical
  let R := MvPolynomial σ k
  let K := FractionRing R
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let v : Fin (n + 1) → R := fun j => MvPolynomial.C (c j)
  have hdet : (borderColumn M v).det = 0 := by
    rw [det_borderColumn]
    simpa only [v, ← MvPolynomial.smul_eq_C_mul] using hc
  let N := M.map (algebraMap R K)
  have hdetK : (borderColumn N (fun j => algebraMap R K (v j))).det = 0 := by
    have he : borderColumn N (fun j => algebraMap R K (v j)) =
        (borderColumn M v).map (algebraMap R K) := by
      ext i j
      cases j using Fin.cases <;> rfl
    have hd : ((borderColumn M v).map (algebraMap R K)).det =
        algebraMap R K (borderColumn M v).det :=
      ((algebraMap R K).map_det (borderColumn M v)).symm
    rw [he, hd, hdet, map_zero]
  obtain ⟨r, hr⟩ := mem_range_of_det_borderColumn_eq_zero N _
    (linearIndependent_fraction_cols_of_gcdOne_minors M hgcd) hdetK
  obtain ⟨s, hs⟩ := exists_mulVec_of_fraction_of_gcdOne_minors M v r hr hgcd
  have he := congrArg (MvPolynomial.eval z) (congrFun hs i)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hzero, zero_mul,
    Finset.sum_const_zero, v, MvPolynomial.eval_C] at he
  exact he.symm

/-- The maximal-minor span has exactly the number of rows. -/
theorem finrank_signedMaximalMinor_span
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k)) (z : σ → k)
    (hzero : ∀ i j, MvPolynomial.eval z (M i j) = 0)
    (hgcd : ∀ a : MvPolynomial σ k,
      (∀ row : Fin n → Fin (n + 1), a ∣ (M.submatrix row id).det) → IsUnit a) :
    Module.finrank k (Submodule.span k (Set.range (signedMaximalMinor M))) = n + 1 := by
  simpa only [Fintype.card_fin] using
    finrank_span_eq_card (linearIndependent_signedMaximalMinor_of_gcdOne M z hzero hgcd)

end Matrix
