/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-! # Dual coefficients for generators of a Dedekind ideal -/

public section

namespace Ideal

/-- A nonzero family has dual coefficients with a common nonzero denominator that divides
every cross product. -/
theorem exists_dual_generators {D : Type} [CommRing D] [IsDedekindDomain D] {n : ℕ}
    (x : Fin n → D) (hx : ∃ i, x i ≠ 0) :
    ∃ (r : D) (z : Fin n → D), r ≠ 0 ∧ (∑ i, x i * z i) = r ∧ ∀ i j, r ∣ z i * x j := by
  obtain ⟨i, hi⟩ := hx
  let I : Ideal D := Ideal.span (Set.range x)
  have hI : Ideal.span {x i} ≤ I :=
    (span_singleton_le_iff_mem I).mpr (subset_span (Set.mem_range_self i))
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hI
  have hr : x i ∈ J • Submodule.span D (Set.range x) := by
    change x i ∈ J • I
    rw [Ideal.smul_eq_mul, mul_comm J I, ← hJ]
    exact mem_span_singleton_self _
  obtain ⟨z, hzJ, hz⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J x (x i)).mp hr
  refine ⟨x i, z, hi, ?_, ?_⟩
  · rw [Finsupp.sum_fintype z (fun j c ↦ c • x j) (fun _ ↦ zero_smul _ _)] at hz
    simpa only [smul_eq_mul, mul_comm] using hz
  · intro j l
    apply mem_span_singleton.mp
    rw [hJ, mul_comm (z j) (x l)]
    exact Ideal.mul_mem_mul (subset_span (Set.mem_range_self l)) (hzJ j)

end Ideal
