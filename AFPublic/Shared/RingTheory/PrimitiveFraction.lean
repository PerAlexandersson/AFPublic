/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Choose

/-! # Primitive representatives of vectors over a fraction field -/

public section

/-- A nonzero finite vector over the fraction field of a principal ideal domain can be
rescaled to integral coordinates that generate the unit ideal. -/
theorem exists_primitive_fraction {R F I : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I]
    (w : I → F) (hw : w ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ (∀ i, c * w i ∈ (algebraMap R F).range) ∧
      ∃ r : I → R, ∑ i, algebraMap R F (r i) * (c * w i) = 1 := by
  let φ := algebraMap R F
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
  have hd0 : φ (d : R) ≠ 0 := by
    intro hz
    exact nonZeroDivisors.coe_ne_zero d
      ((IsFractionRing.injective R F) (hz.trans (map_zero φ).symm))
  have hlift (i : I) : ∃ a : R, φ a = φ (d : R) * w i := by
    obtain ⟨a, ha⟩ := hd i
    exact ⟨a, by simpa only [Algebra.smul_def] using ha⟩
  choose a ha using hlift
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span (Set.range a))
  change Ideal.span (Set.range a) = Ideal.span {g} at hg
  have hdiv (i : I) : g ∣ a i := by
    apply Ideal.mem_span_singleton.mp
    rw [← hg]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose b hb using hdiv
  have hg0 : φ g ≠ 0 := by
    intro hz
    apply hw
    funext i
    have hwi : φ (d : R) * w i = 0 := by rw [← ha i, hb i, map_mul, hz, zero_mul]
    exact (mul_eq_zero.mp hwi).resolve_left hd0
  let c := (φ g)⁻¹ * φ (d : R)
  have hcb (i : I) : c * w i = φ (b i) := by
    change ((φ g)⁻¹ * φ (d : R)) * w i = _
    rw [mul_assoc, ← ha i, hb i, map_mul, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
  have hgmem : g ∈ Ideal.span (Set.range a) := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_singleton g)
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hgmem
  refine ⟨c, mul_ne_zero (inv_ne_zero hg0) hd0, fun i ↦ ⟨b i, (hcb i).symm⟩, r, ?_⟩
  have hsum : ∑ i, φ (r i) * φ (a i) = φ g := by
    simpa only [map_sum, map_mul] using congrArg φ hr
  apply mul_left_cancel₀ hg0
  calc
    _ = ∑ i, φ (r i) * φ (a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcb i, hb i, map_mul]
      ac_rfl
    _ = φ g * 1 := by rw [hsum, mul_one]
