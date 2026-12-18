/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Operations

/-! # Extension of scalar ideals from a valuation ring -/

public section

namespace ValuationRing

variable {R S : Type} [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [Algebra R S]

/-- A finite sum of multiples from the base is a single multiple, since the base
coefficients are totally ordered by divisibility. -/
theorem exists_smul_of_mem_map (p : Ideal R) {x : S}
    (hx : x ∈ Ideal.map (algebraMap R S) p) : ∃ a ∈ p, ∃ y : S, x = a • y := by
  change x ∈ Submodule.span S (algebraMap R S '' (p : Set R)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, 1, by rw [Algebra.smul_def, mul_one]⟩
  | zero => exact ⟨0, p.zero_mem, 0, (zero_smul _ _).symm⟩
  | smul s _ _ ih =>
    obtain ⟨a, ha, y, rfl⟩ := ih
    exact ⟨a, ha, s • y, smul_comm s a y⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨a, ha, y, rfl⟩ := ih
    obtain ⟨b, hb, z, rfl⟩ := ik
    rcases dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨a, ha, y + c • z, by rw [smul_add, mul_smul]⟩
    · exact ⟨b, hb, c • y + z, by rw [smul_add, mul_smul]⟩

/-- Saturation ensures that passage to a fiber preserves the inclusion of the ideal. -/
theorem inf_map_eq_mul_of_saturated (p : Ideal R) (I : Ideal S)
    (hs : ∀ a : R, a ≠ 0 → ∀ x : S, a • x ∈ I → x ∈ I) :
    Ideal.map (algebraMap R S) p ⊓ I = Ideal.map (algebraMap R S) p * I := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro x hx
  obtain ⟨a, ha, y, rfl⟩ := exists_smul_of_mem_map p hx.1
  by_cases h : a = 0
  · rw [h, zero_smul]
    exact Ideal.zero_mem _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (hs a h y hx.2)

end ValuationRing
