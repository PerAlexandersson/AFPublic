/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic derivatives of primitive scalar ratios -/

public section

namespace Derivation

variable {R F I : Type} [CommRing R] [Field F] [Algebra R F] [Fintype I]

private theorem integral_ratio_of_primitive (w : I → F) {c d : F} (hc : c ≠ 0)
    (hdi : ∀ i, IsIntegral R (d * w i))
    (hr : ∃ r : I → F, (∀ i, IsIntegral R (r i)) ∧ ∑ i, r i * (c * w i) = 1) :
    IsIntegral R (d / c) := by
  obtain ⟨r, hri, hsum⟩ := hr
  have he : d / c = ∑ i, r i * (d * w i) := by
    calc
      _ = (d / c) * ∑ i, r i * (c * w i) := by rw [hsum, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = r i * (((d / c) * c) * w i) := by ac_rfl
          _ = _ := by rw [div_mul_cancel₀ d hc]
  rw [he]
  exact IsIntegral.sum _ fun i _ ↦ (hri i).mul (hdi i)

/-- Two integral primitive scalings of the same family have an integral
difference of logarithmic derivatives. -/
theorem primitive_log_sub (δ : Derivation ℤ F F)
    (hd : ∀ x : F, IsIntegral R x → IsIntegral R (δ x))
    (w : I → F) {c d : F} (hc : c ≠ 0) (hd' : d ≠ 0)
    (hci : ∀ i, IsIntegral R (c * w i)) (hdi : ∀ i, IsIntegral R (d * w i))
    (hr : ∃ r : I → F, (∀ i, IsIntegral R (r i)) ∧ ∑ i, r i * (c * w i) = 1)
    (hs : ∃ s : I → F, (∀ i, IsIntegral R (s i)) ∧ ∑ i, s i * (d * w i) = 1) :
    IsIntegral R (δ c / c - δ d / d) := by
  have hcd : IsIntegral R (c / d) := integral_ratio_of_primitive w hd' hci hs
  have hdc : IsIntegral R (d / c) := integral_ratio_of_primitive w hc hdi hr
  have he : δ (c / d) * (d / c) = δ c / c - δ d / d := by
    rw [δ.leibniz_div]
    simp only [smul_eq_mul]
    field_simp [hc, hd']
  rw [← he]
  exact (hd _ hcd).mul hdc

end Derivation
