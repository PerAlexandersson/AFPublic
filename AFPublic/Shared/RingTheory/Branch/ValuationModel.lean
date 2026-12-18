/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Localization.AsSubring

/-! # A valuation localization inside the ambient field -/

public section

namespace Subalgebra

/-- A valuation localization at a prime can be realized in the fraction field, with
explicit denominators outside the prime. -/
theorem valuation_model {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) [IsFractionRing A F] (q : Ideal A) [q.IsPrime]
    [ValuationRing (Localization.AtPrime q)] :
    ∃ L : Subalgebra K F, A ≤ L ∧ (∀ x : F, x ∈ L ∨ x⁻¹ ∈ L) ∧
      (∀ z ∈ L, ∃ d : A, d ∉ q ∧ (d : F) * z ∈ A) ∧
      ∀ d : A, d ∉ q → (d : F)⁻¹ ∈ L := by
  let U := Localization.subalgebra.ofField F q.primeCompl q.primeCompl_le_nonZeroDivisors
  let L := U.restrictScalars K
  let e : Localization.AtPrime q ≃ₐ[A] U := Localization.algEquiv q.primeCompl U
  let : ValuationRing U := Function.Surjective.valuationRing e.toRingEquiv.toRingHom e.surjective
  refine ⟨L, fun x hx ↦ U.algebraMap_mem ⟨x, hx⟩, ?_, ?_, ?_⟩
  · intro x
    rcases ValuationRing.isInteger_or_isInteger U x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl (ha ▸ a.property)
    · exact Or.inr (ha ▸ a.property)
  · intro z hz
    let w : U := ⟨z, hz⟩
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj q.primeCompl w
    have hb : z * (↑(b : A) : F) = (a : F) := congrArg Subtype.val hab
    refine ⟨b, b.property, ?_⟩
    rw [mul_comm, hb]
    exact a.property
  · intro d hd
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units U (⟨d, hd⟩ : q.primeCompl))
    have he : (a : F) = (d : F)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val ha)
    exact he ▸ a.property

end Subalgebra
