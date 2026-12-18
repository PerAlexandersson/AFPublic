/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Algebra.Equiv

/-! # Automorphisms of a normalized affine model -/

public section

namespace Subalgebra

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F]

/-- An automorphism preserving the affine algebra preserves its normalization. -/
theorem stable_normalization (R : Subalgebra K F) (τ : F ≃+* F)
    (h : ∀ x ∈ R, τ x ∈ R) (z : F) (hz : IsIntegral R z) : IsIntegral R (τ z) := by
  let g : R →+* R := (τ.toRingHom.comp R.val.toRingHom).codRestrict R (fun x ↦ h _ x.property)
  exact IsIntegral.map_of_comp_eq g τ.toRingHom rfl hz

/-- Acting on scalars while fixing the generators preserves the coordinate ring. -/
theorem stable_generators {X : Set F} (σ : K ≃ₐ[k] K) (τ : F ≃+* F)
    (he : ∀ a, τ (algebraMap K F a) = algebraMap K F (σ a)) (hx : ∀ x ∈ X, τ x = x)
    (x : F) (h : x ∈ Algebra.adjoin K X) : τ x ∈ Algebra.adjoin K X := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [hx z hz]; exact Algebra.subset_adjoin hz
  | algebraMap a => rw [he]; exact (Algebra.adjoin K X).algebraMap_mem _
  | add z w _ _ hz hw => rw [map_add]; exact (Algebra.adjoin K X).add_mem hz hw
  | mul z w _ _ hz hw => rw [map_mul]; exact (Algebra.adjoin K X).mul_mem hz hw

end Subalgebra
