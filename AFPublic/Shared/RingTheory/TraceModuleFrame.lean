/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModule
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# Vector fields in a commuting frame

For Lemma 9.2 (`lem:symbol`) we need the coordinate bracket, including the derivatives
of its coefficients, both on the ground field and on the differential module.
-/

public section

noncomputable section

namespace DifferentialModule

variable {K : Type*} [Field K] {m : ℕ}

@[simp] theorem vectorField_apply (δ : Fin m → Derivation ℤ K K) (x : Fin m → K) (c : K) :
    vectorField δ x c = ∑ i, x i * δ i c := by
  simp [vectorField]

/-- Coefficients of the commutator in commuting coordinate directions. -/
@[expose] def vectorBracket (δ : Fin m → Derivation ℤ K K) (x y : Fin m → K) : Fin m → K :=
  fun j ↦ vectorField δ x (y j) - vectorField δ y (x j)

/-- The coefficient bracket represents the actual commutator of derivations. -/
theorem vectorField_vectorBracket (δ : Fin m → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (x y : Fin m → K) :
    vectorField δ (vectorBracket δ x y) = ⁅vectorField δ x, vectorField δ y⁆ := by
  apply DFunLike.ext
  intro c
  simp only [Derivation.commutator_apply, vectorField_apply, vectorBracket,
    map_sum, Derivation.leibniz, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hsecond : (∑ j, ∑ i, y j * (x i * δ i (δ j c))) =
      ∑ j, ∑ i, x j * (y i * δ i (δ j c)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hδ i j c]
    ring
  rw [hsecond]
  simp only [mul_left_comm, mul_comm]
  ring

/-- Taking the actual derivation represented by a coefficient vector is coefficient-linear. -/
@[expose] def vectorFieldLinear (δ : Fin m → Derivation ℤ K K) :
    (Fin m → K) →ₗ[K] Derivation ℤ K K where
  toFun := vectorField δ
  map_add' x y := by simp [vectorField, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [vectorField, Finset.smul_sum, smul_smul]

/-- Independence of the coordinate derivations makes their coefficient representation unique. -/
theorem vectorField_injective (δ : Fin m → Derivation ℤ K K)
    (hδ : LinearIndependent K δ) : Function.Injective (vectorField δ) :=
  hδ.fintypeLinearCombination_injective

end DifferentialModule
