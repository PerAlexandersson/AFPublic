/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.CycleInvariant
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Polynomial algebra for a residue cycle -/

public section

noncomputable section

namespace MvPolynomial

variable {σ ι K : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι]

/-- Finitely many functions nonzero in the same integral affine coordinate ring have
one common geometric point where all are nonzero. Opposite edges of a two-cycle are
included: no independence between the witness functions is needed. -/
theorem exists_simultaneous_nonvanishing_mod_prime
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (f : ι → MvPolynomial σ K)
    (hf : ∀ i, f i ∉ I) :
    ∃ x : σ → K, x ∈ zeroLocus K I ∧ ∀ i, aeval x (f i) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  have hp : (∏ i, f i) ∉ I := by
    intro hp
    have hne : Ideal.Quotient.mk I (∏ i, f i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ h ↦
        hf i (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact hne (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have hnot : ¬ ∀ x, x ∈ zeroLocus K I → aeval x (∏ i, f i) = 0 := by
    intro h
    apply hp
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) I]
    exact h
  push Not at hnot
  obtain ⟨x, hx, hprod⟩ := hnot
  refine ⟨x, hx, ?_⟩
  rw [map_prod] at hprod
  exact fun i ↦ (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)

variable {R : Type*} [CommSemiring R]

end MvPolynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The unique determinant permutation of the cyclic residual matrix gives the full
squarefree coefficient, with its sign. The permutation need not be a single cycle for
this algebraic identity. -/
theorem det_cycle_linear_coefficient (next : Equiv.Perm ι) (ρ : ι → R) :
    (Matrix.det (fun i j ↦ if next i = j then
        MvPolynomial.C (ρ i) * MvPolynomial.X i else 0)).coeff
        (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) =
      (Equiv.Perm.sign next : R) * ∏ i, ρ i := by
  classical
  rw [det_cycle_entries, Finset.prod_mul_distrib, ← map_prod MvPolynomial.C]
  have hsign : (Equiv.Perm.sign next : MvPolynomial ι R) =
      MvPolynomial.C (Equiv.Perm.sign next : R) := by simp
  rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  suffices h : (∏ i, (MvPolynomial.X i : MvPolynomial ι R)).coeff
      (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) = 1 by rw [h, mul_one]
  have he : Finsupp.onFinset Finset.univ (fun _ : ι ↦ 1) (by simp) =
      Finsupp.indicator Finset.univ (fun _ _ ↦ 1) := by ext i; simp
  rw [he]
  simpa only [pow_one, ite_true, eq_self] using
    MvPolynomial.coeff_prod_X_pow (Finsupp.indicator Finset.univ (fun _ _ ↦ 1))
      (fun _ : ι ↦ 1) Finset.univ

end Matrix
