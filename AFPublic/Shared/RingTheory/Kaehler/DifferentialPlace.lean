/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Tactic

/-!
# Places compatible with coefficient derivations

For the rational directions in `sec:kernel` we specialize the free
parameters to zero. We pair each place with lifts of derivations
that commute with specialization.
-/

public section

/-- A valuation with residue field the base, together with the
existence of compatible lifts of all absolute derivations. -/
structure DifferentialPlace (L K : Type) [Field L] [Field K] [Algebra L K] where
  S : Subalgebra L K
  e : S →ₐ[L] L
  valuation : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S
  unit : ∀ x : S, e x ≠ 0 → x.val⁻¹ ∈ S
  lift : ∀ X : Derivation ℤ L L, ∃ Y : Derivation ℤ K K,
    (∀ a, Y (algebraMap L K a) = algebraMap L K (X a)) ∧
      ∀ a : S, ∃ b : S, Y a.val = b.val ∧ e b = X (e a)

namespace DifferentialPlace

variable {k L K : Type} [Field k] [Field L] [Field K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- Compose with a valuation of the coefficient field. -/
theorem valuation_over (p : DifferentialPlace L K)
    (A : Subalgebra k L) (hA : ∀ x : L, x ∈ A ∨ x⁻¹ ∈ A) :
    ∃ B : Subalgebra k K, (∀ x : K, x ∈ B ∨ x⁻¹ ∈ B) ∧
      ∀ x : B, ∃ a : p.S, a.val = x.val ∧ p.e a ∈ A := by
  let B : Subalgebra k K := {
    carrier := {x | ∃ a : p.S, a.val = x ∧ p.e a ∈ A}
    algebraMap_mem' := fun c ↦
      ⟨algebraMap L p.S (algebraMap k L c), (IsScalarTower.algebraMap_apply k L K c).symm,
        by rw [p.e.commutes]; exact A.algebraMap_mem c⟩
    add_mem' := by
      rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
      exact ⟨a + b, rfl, by rw [map_add]; exact A.add_mem ha hb⟩
    mul_mem' := by
      rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
      exact ⟨a * b, rfl, by rw [map_mul]; exact A.mul_mem ha hb⟩
  }
  refine ⟨B, ?_, fun x ↦ x.property⟩
  have aux (a : p.S) : a.val ∈ B ∨ a.val⁻¹ ∈ B := by
    by_cases h : p.e a ∈ A
    · exact Or.inl ⟨a, rfl, h⟩
    have hn : p.e a ≠ 0 := fun h₀ ↦ h (h₀.symm ▸ A.zero_mem)
    have ha : a.val ≠ 0 := fun he ↦ hn ((congrArg p.e (show a = 0 from Subtype.ext he)).trans
      (map_zero _))
    let b : p.S := ⟨a.val⁻¹, p.unit a hn⟩
    have hab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ ha)
    have he : p.e b = (p.e a)⁻¹ := by
      apply mul_left_cancel₀ hn
      rw [← map_mul, hab, map_one, mul_inv_cancel₀ hn]
    exact Or.inr ⟨b, rfl, he.symm ▸ (hA _).resolve_left h⟩
  intro x
  rcases p.valuation x with h | h
  · exact aux ⟨x, h⟩
  · simpa only [inv_inv] using (aux ⟨x⁻¹, h⟩).symm

end DifferentialPlace
