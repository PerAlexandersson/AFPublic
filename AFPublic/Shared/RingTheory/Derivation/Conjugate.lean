/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel

/-! # Conjugating derivations by field automorphisms -/

public section

namespace Derivation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

local notation "D" => Derivation ℤ K K

private noncomputable def conjugateAt (g : K ≃ₐ[k] K) (X : D) : D where
  toLinearMap :=
    { toFun := fun a ↦ g (X (g.symm a))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_zsmul, RingHom.id_apply] }
  map_one_eq_zero' := by
    change g (X (g.symm 1)) = 0
    simp only [map_one, X.map_one_eq_zero, map_zero]
  leibniz' a b := by
    change g (X (g.symm (a * b))) = a * g (X (g.symm b)) + b * g (X (g.symm a))
    simp only [map_mul, leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

/-- Conjugation by a field automorphism is semilinear over that automorphism. -/
noncomputable def conjDeriv (g : K ≃ₐ[k] K) :
    haveI := RingHomInvPair.of_ringEquiv g.toRingEquiv
    haveI := RingHomInvPair.of_ringEquiv_symm g.toRingEquiv
    D ≃ₛₗ[(g.toRingEquiv : K →+* K)] D :=
  haveI := RingHomInvPair.of_ringEquiv g.toRingEquiv
  haveI := RingHomInvPair.of_ringEquiv_symm g.toRingEquiv
  { toFun := conjugateAt g
    invFun := conjugateAt g.symm
    left_inv X := by
      ext a
      change g.symm (g (X (g.symm (g a)))) = X a
      simp only [AlgEquiv.symm_apply_apply]
    right_inv X := by
      ext a
      change g (g.symm (X (g (g.symm a)))) = X a
      simp only [AlgEquiv.apply_symm_apply]
    map_add' X Y := by
      ext a
      change g (X (g.symm a) + Y (g.symm a)) = g (X (g.symm a)) + g (Y (g.symm a))
      exact map_add g _ _
    map_smul' c X := by
      ext a
      change g (c * X (g.symm a)) = g c * g (X (g.symm a))
      exact map_mul g _ _ }

@[simp]
theorem conjDeriv_apply (g : K ≃ₐ[k] K) (X : D) (a : K) :
    conjDeriv g X a = g (X (g.symm a)) := by rfl

/-- Conjugation by an automorphism over the ground field preserves relative derivations. -/
theorem conjDeriv_mem_relative (g : K ≃ₐ[k] K) (X : D) :
    conjDeriv g X ∈ relative k K ↔ X ∈ relative k K := by
  rw [mem_relative, mem_relative]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · apply g.injective
    simpa only [conjDeriv_apply, g.symm.commutes, map_zero] using h a
  · rw [conjDeriv_apply g X, g.symm.commutes, h a, map_zero]

end Derivation
