/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Degree bounds for proportional systems of maximal minors

Proportionality to the maximal minors of a matrix with low column degrees forces a
high-degree common factor in the maximal minors of a matrix of linear forms.
-/

public section

namespace Matrix

open MvPolynomial

variable {k σ : Type*} [Field k] {n : ℕ}

/-- The degree of each signed cofactor is the sum of the homogeneous column degrees. -/
theorem isHomogeneous_signedMaximalMinor
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k)) (w : Fin n → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous (w j)) (i : Fin (n + 1)) :
    (signedMaximalMinor M i).IsHomogeneous (∑ j, w j) := by
  have hdet : (M.submatrix i.succAbove id).det.IsHomogeneous (∑ j, w j) := by
    rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro π _
    have hprod := IsHomogeneous.prod Finset.univ
      (fun j => M (i.succAbove (π j)) j) w (fun j _ => hM _ j)
    simpa only [map_intCast, submatrix_apply, id_eq] using
      hprod.C_mul ((Equiv.Perm.sign π : ℤ) : k)
  simpa only [signedMaximalMinor, map_pow, map_neg, map_one] using hdet.C_mul ((-1 : k) ^ i.val)

/-- If two systems of maximal minors are proportional and have a common nonzero coordinate,
then the linear matrix has a common cofactor factor of degree at least the number of columns
minus the sum of the homogeneous column degrees of the second matrix. -/
theorem exists_large_common_factor_of_proportional
    (M N : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k)) (w : Fin n → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (hN : ∀ i j, (N i j).IsHomogeneous (w j))
    (i : Fin (n + 1)) (hp : signedMaximalMinor M i ≠ 0) (hq : signedMaximalMinor N i ≠ 0)
    (hprop : ∀ j, signedMaximalMinor M i * signedMaximalMinor N j =
      signedMaximalMinor N i * signedMaximalMinor M j) :
    ∃ f : MvPolynomial σ k, f ≠ 0 ∧ (∀ j, f ∣ signedMaximalMinor M j) ∧
      n ≤ f.totalDegree + ∑ j, w j := by
  let p := signedMaximalMinor M i
  let q := signedMaximalMinor N i
  have hpdeg : p.totalDegree = n := by
    simpa using (isHomogeneous_signedMaximalMinor M (fun _ => 1) hM i).totalDegree hp
  have hqdeg : q.totalDegree = ∑ j, w j :=
    (isHomogeneous_signedMaximalMinor N w hN i).totalDegree hq
  let _ : NormalizedGCDMonoid (MvPolynomial σ k) := Classical.choice inferInstance
  let g := GCDMonoid.gcd p q
  have hg : g ≠ 0 := gcd_ne_zero_of_left hp
  obtain ⟨f, hf⟩ : g ∣ p := gcd_dvd_left _ _
  have hf0 : f ≠ 0 := by
    intro hz
    exact hp (show p = 0 by rw [hf, hz, mul_zero])
  refine ⟨f, hf0, ?_, ?_⟩
  · intro j
    have hdvd : p ∣ q * signedMaximalMinor M j := ⟨signedMaximalMinor N j, (hprop j).symm⟩
    have hgdvd : p ∣ g * signedMaximalMinor M j := dvd_gcd_mul_of_dvd_mul hdvd
    rwa [hf, mul_dvd_mul_iff_left hg] at hgdvd
  · have hgdeg : g.totalDegree ≤ q.totalDegree :=
      totalDegree_le_of_dvd_of_isDomain (gcd_dvd_right p q) hq
    calc
      n = p.totalDegree := hpdeg.symm
      _ = f.totalDegree + g.totalDegree := by
        rw [hf, totalDegree_mul_of_isDomain hg hf0, add_comm]
      _ ≤ f.totalDegree + ∑ j, w j := by
        rw [← hqdeg]
        exact Nat.add_le_add_left hgdeg _

end Matrix
