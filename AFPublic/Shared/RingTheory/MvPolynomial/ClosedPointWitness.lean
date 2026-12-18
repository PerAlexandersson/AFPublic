/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-!
# Realizing finitely many equations and nonvanishing conditions at one closed point

This is the closed-point direction of `simp-P73/IDEAS.md`, route 2. All conditions
share one set of variables; in particular, target variables are not chosen anew
for each edge. No radicality of the equation ideal is assumed.
-/

public section

namespace MvPolynomial

variable {k L σ ι : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Finite σ]

/-- A field-valued point with a nonzero polynomial value descends to a closed point
with the same equations and nonvanishing condition. -/
theorem exists_closed_point_of_extension_point (f : ι → MvPolynomial σ k)
    (P : MvPolynomial σ k) (x : σ → L)
    (hf : ∀ i, aeval x (f i) = 0) (hP : aeval x P ≠ 0) :
    ∃ y : σ → k, (∀ i, eval y (f i) = 0) ∧ eval y P ≠ 0 := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range f)
  have hI : I ≤ RingHom.ker (aeval x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hf i
  have hnot : P ∉ I.radical := by
    rintro ⟨n, hn⟩
    have he : aeval x P ^ n = 0 := by simpa using hI hn
    exact hP (eq_zero_of_pow_eq_zero he)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I, mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨y, hy, hPy⟩ := hnot
  refine ⟨y, fun i => ?_, ?_⟩
  · simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hy (f i) (Ideal.subset_span (Set.mem_range_self i))
  · simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hPy

/-- Finitely many edge numerators and surviving equation coefficients can be
retained simultaneously, at a single closed target. -/
theorem exists_closed_point_of_extension_point_finset
    (f : ι → MvPolynomial σ k) {κ : Type*} (s : Finset κ)
    (P : κ → MvPolynomial σ k) (x : σ → L)
    (hf : ∀ i, aeval x (f i) = 0) (hP : ∀ j ∈ s, aeval x (P j) ≠ 0) :
    ∃ y : σ → k, (∀ i, eval y (f i) = 0) ∧ ∀ j ∈ s, eval y (P j) ≠ 0 := by
  classical
  have hprod : aeval x (∏ j ∈ s, P j) ≠ 0 := by
    simpa using Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨y, hy, hPy⟩ := exists_closed_point_of_extension_point f (∏ j ∈ s, P j) x hf hprod
  refine ⟨y, hy, ?_⟩
  rw [map_prod] at hPy
  exact Finset.prod_ne_zero_iff.mp hPy

end MvPolynomial
