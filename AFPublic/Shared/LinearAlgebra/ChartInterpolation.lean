/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Interpolation over the local ring of a product chart -/

public section

namespace Matrix

variable {S k I : Type*} [CommRing S] [Field k] [Fintype I]

/-- If the specialized evaluations separate sections, arbitrary prescribed
values can be interpolated over the local ring. -/
theorem interpolate_of_specialization (ρ : S →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)
    (A : Matrix I I S) (h : ∀ v, (A.map ρ) *ᵥ v = 0 → v = 0) (b : I → S) :
    ∃ w, A *ᵥ w = b := by
  classical
  have hi : Function.Injective (A.map ρ).mulVec := by
    intro v w he
    exact sub_eq_zero.mp (h _ (by rw [mulVec_sub, he, sub_self]))
  have hd := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)
  have hu : IsUnit A := by
    apply (isUnit_iff_isUnit_det A).mpr
    apply hρ
    rw [RingHom.map_det]
    exact hd.ne_zero
  obtain ⟨B, hb⟩ := hu.exists_right_inv
  exact ⟨B *ᵥ b, by rw [mulVec_mulVec, hb, one_mulVec]⟩

end Matrix
