/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # Restricting a derivation to a localized subalgebra -/

public section

namespace Derivation

/-- A derivation preserving a subalgebra also preserves an overring obtained by adjoining
inverses of denominators from that subalgebra. -/
theorem velocity_localization {K E : Type} [Field K] [Field E] [Algebra K E]
    {U R : Subalgebra K E} (hu : U ≤ R)
    (hf : ∀ z ∈ R, ∃ b ∈ U, b ≠ 0 ∧ b⁻¹ ∈ R ∧ b * z ∈ U)
    (Y : Derivation ℤ E E) (hy : ∀ a ∈ U, Y a ∈ U) :
    ∃ Z : Derivation ℤ R R, ∀ z : R, (Z z : E) = Y (z : E) := by
  have hY (z : R) : Y (z : E) ∈ R := by
    obtain ⟨b, hbU, hb, hbi, hbz⟩ := hf (z : E) z.property
    have he : Y (z : E) = b⁻¹ * (Y (b * (z : E)) - (z : E) * Y b) := by
      rw [Y.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right,
        ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    rw [he]
    exact R.mul_mem hbi (R.sub_mem (hu (hy _ hbz)) (R.mul_mem z.property (hu (hy _ hbU))))
  let Z : Derivation ℤ R R :=
    { toFun := fun z ↦ ⟨Y (z : E), hY z⟩
      map_add' := fun a b ↦ Subtype.ext (Y.map_add (a : E) (b : E))
      map_smul' := fun c a ↦ Subtype.ext (Y.map_smul c (a : E))
      map_one_eq_zero' := Subtype.ext Y.map_one_eq_zero
      leibniz' := fun a b ↦ Subtype.ext (Y.leibniz (a : E) (b : E)) }
  exact ⟨Z, fun _ ↦ rfl⟩

end Derivation
