/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Detecting a coefficient whose inverse lies in a valuation subring -/

public section

namespace Subalgebra

/-- If the inverse of a nonzero scalar combination lies in a valuation
subring, so does the inverse of at least one nonzero entry. -/
theorem exists_inverse_coefficient {k C L M I : Type} [Field k] [Field C] [Field L]
    [Field M] [Algebra k L] [Algebra C M] [Algebra L M] [Fintype I]
    (A : Subalgebra k L) (V : Subalgebra C M) (hv : ∀ x : M, x ∈ V ∨ x⁻¹ ∈ V)
    (he : ∀ x : L, algebraMap L M x ∈ V ↔ x ∈ A) (c : I → C) (y : I → L)
    (hne : (∑ i, c i • algebraMap L M (y i)) ≠ 0)
    (hin : (∑ i, c i • algebraMap L M (y i))⁻¹ ∈ V) :
    ∃ i, y i ≠ 0 ∧ (y i)⁻¹ ∈ A := by
  let W := ValuationSubring.ofSubring V.toSubring hv
  by_contra hn
  have hs : (∑ i, c i • algebraMap L M (y i)) ∈ W.nonunits := by
    apply sum_mem
    intro i _
    apply W.mem_nonunits_iff_or.mpr
    by_cases hci : c i = 0
    · left
      simp [hci]
    by_cases hyi : y i = 0
    · left
      simp [hyi]
    right
    intro hi
    have hci' : algebraMap C M (c i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap C M).injective).mpr hci
    have hm : (c i • algebraMap L M (y i))⁻¹ * algebraMap C M (c i) ∈ V :=
      V.mul_mem hi (V.algebraMap_mem (c i))
    rw [Algebra.smul_def, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hci', mul_one] at hm
    exact hn ⟨i, hyi, (he _).mp (by rwa [map_inv₀])⟩
  exact (W.mem_nonunits_iff_or.mp hs).elim hne (fun h ↦ h hin)

end Subalgebra
