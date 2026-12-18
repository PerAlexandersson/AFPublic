/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
import AFPublic.Shared.LinearAlgebra.Matrix.ConstantColumns
public import AFPublic.Shared.LinearAlgebra.Matrix.CofactorDegree
public import AFPublic.Shared.LinearAlgebra.Matrix.CofactorRankDrop
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-! # Size of the common factor of maximal minors of a linear matrix -/

public section

namespace Matrix

variable {K : Type*} [Field K] {n : ℕ}

private theorem det_border_eq_zero_of_mem (M : Matrix (Fin (n + 1)) (Fin n) K)
    (v : Fin (n + 1) → K) (hv : v ∈ LinearMap.range M.mulVecLin) :
    (borderColumn M v).det = 0 := by
  apply det_eq_zero_of_not_linearIndependent_cols
  have he : (borderColumn M v).col = Fin.cons v M.col := by
    funext j i
    cases j using Fin.cases <;> rfl
  rw [range_mulVecLin] at hv
  rw [he, linearIndependent_finCons]
  exact fun h => h.2 hv

/-- Two systems of maximal minors have the same ratios if the second
matrix has independent columns lying in the range of the first. -/
theorem signedMaximalMinor_proportional (M N : Matrix (Fin (n + 1)) (Fin n) K)
    (hi : LinearIndependent K N.col) (h : ∀ j, N.col j ∈ LinearMap.range M.mulVecLin)
    (i j : Fin (n + 1)) :
    signedMaximalMinor M i * signedMaximalMinor N j =
      signedMaximalMinor N i * signedMaximalMinor M j := by
  let v : Fin (n + 1) → K :=
    Pi.single i (signedMaximalMinor N j) - Pi.single j (signedMaximalMinor N i)
  have he (A : Matrix (Fin (n + 1)) (Fin n) K) :
      (borderColumn A v).det =
        signedMaximalMinor N j * signedMaximalMinor A i -
        signedMaximalMinor N i * signedMaximalMinor A j := by
    rw [det_borderColumn]
    simp [v, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]
  have hn := mem_range_of_det_borderColumn_eq_zero N v hi (by rw [he, mul_comm, sub_self])
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  have hz := det_border_eq_zero_of_mem M v (hle hn)
  rw [he, sub_eq_zero, mul_comm (signedMaximalMinor N j)] at hz
  exact hz

variable {k σ : Type*} [Field k]

/-- Lift the proportionality to the polynomial ring, then cancel the
degree of the smaller set of minors. -/
private theorem common_factor_of_range
    (M N : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k)) (w : Fin n → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (hN : ∀ i j, (N i j).IsHomogeneous (w j))
    (h : ∃ i, signedMaximalMinor M i ≠ 0)
    (hi : LinearIndependent (FractionRing (MvPolynomial σ k))
      (N.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).col)
    (hr : ∀ j, (N.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).col j ∈
      LinearMap.range (M.map (algebraMap (MvPolynomial σ k)
        (FractionRing (MvPolynomial σ k)))).mulVecLin) :
    ∃ f : MvPolynomial σ k, f ≠ 0 ∧ (∀ j, f ∣ signedMaximalMinor M j) ∧
      n ≤ f.totalDegree + ∑ j, w j := by
  let R := MvPolynomial σ k
  let L := FractionRing R
  let ι := algebraMap R L
  have he (i j) : signedMaximalMinor M i * signedMaximalMinor N j =
      signedMaximalMinor N i * signedMaximalMinor M j := by
    apply IsFractionRing.injective R L
    simp only [map_mul, map_signedMaximalMinor]
    exact signedMaximalMinor_proportional _ _ hi hr i j
  obtain ⟨i, hp⟩ := h
  obtain ⟨j, hj⟩ := (linearIndependent_cols_iff_exists_signedMaximalMinor_ne_zero _).mp hi
  have hq : signedMaximalMinor N i ≠ 0 := by
    intro hz
    have hh := he i j
    rw [hz, zero_mul] at hh
    apply hj
    rw [← map_signedMaximalMinor, (mul_eq_zero.mp hh).resolve_left hp, map_zero]
  exact exists_large_common_factor_of_proportional M N w hM hN i hp hq (he i)

/-- A linear matrix with `n+1` rows and `n` columns has a common
factor of its maximal minors of degree at least the deficit of their
span. If all minors vanish, any power of a variable works. -/
theorem exists_large_common_factor_of_linear [Nonempty σ]
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    ∃ f : MvPolynomial σ k, f ≠ 0 ∧ (∀ j, f ∣ signedMaximalMinor M j) ∧
      n + 1 ≤ f.totalDegree +
        Module.finrank k (Submodule.span k (Set.range (signedMaximalMinor M))) := by
  classical
  by_cases hn : ∃ i, signedMaximalMinor M i ≠ 0
  · let R := MvPolynomial σ k
    let L := FractionRing R
    let ι := algebraMap R L
    have hi : LinearIndependent L (M.map ι).col := by
      obtain ⟨i, hi⟩ := hn
      apply (linearIndependent_cols_iff_exists_signedMaximalMinor_ne_zero _).mpr
      refine ⟨i, ?_⟩
      rw [← map_signedMaximalMinor]
      exact ((IsFractionRing.injective R L).ne hi).trans_eq (map_zero ι)
    obtain ⟨N, w, hN, hr, hw, hd⟩ := exists_constant_columns M hM hi
    obtain ⟨f, hf, hdiv, hl⟩ := common_factor_of_range M N w hM hw hn hN hr
    exact ⟨f, hf, hdiv, by lia⟩
  · push Not at hn
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨MvPolynomial.X i ^ (n + 1), pow_ne_zero _ (MvPolynomial.X_ne_zero i), ?_, ?_⟩
    · intro j
      rw [hn]
      exact dvd_zero _
    · rw [MvPolynomial.totalDegree_X_pow]
      exact Nat.le_add_right _ _

end Matrix
