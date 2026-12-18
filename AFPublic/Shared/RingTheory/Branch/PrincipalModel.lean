/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # A smooth principal open as a subalgebra of its function field -/

public section

namespace Subalgebra

/-- After localizing further, a smooth principal open is a finite-type formally smooth
subalgebra of the original function field, with denominators bounded by powers. -/
theorem principal_model {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) [IsFractionRing A F] [Algebra.FiniteType K A]
    (s d : A) (hn : s * d ≠ 0) (hs : Algebra.Smooth K (Localization.Away s)) :
    ∃ B : Subalgebra K F, A ≤ B ∧ Algebra.FiniteType K B ∧ Algebra.FormallySmooth K B ∧
      IsFractionRing B F ∧ ((s * d : A) : F)⁻¹ ∈ B ∧
      ∀ z ∈ B, ∃ n : ℕ, ((s * d : A) : F) ^ n * z ∈ A := by
  let r : A := s * d
  let M := Submonoid.powers r
  let B₀ := Localization.subalgebra.ofField F M (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  let B := B₀.restrictScalars K
  let S := Localization.Away s
  let T := Localization.Away (algebraMap A S d)
  let : IsLocalization.Away r T :=
    inferInstanceAs (IsLocalization.Away (s * d) (Localization.Away (algebraMap A S d)))
  let e : T ≃ₐ[K] B := (IsLocalization.algEquiv M T B₀).restrictScalars K
  have hFT : Algebra.FiniteType K T :=
    inferInstanceAs (Algebra.FiniteType K (Localization.Away (algebraMap A S d)))
  let : Algebra.FormallySmooth K S := hs.formallySmooth
  let : Algebra.FormallySmooth K T :=
    inferInstanceAs (Algebra.FormallySmooth K (Localization.Away (algebraMap A S d)))
  refine ⟨B, fun a ha ↦ B₀.algebraMap_mem ⟨a, ha⟩, hFT.equiv e,
    Algebra.FormallySmooth.of_equiv e, inferInstanceAs (IsFractionRing B₀ F), ?_, ?_⟩
  · change ∃ (a b : A) (_ : b ∈ M), (r : F)⁻¹ = algebraMap A F a * (algebraMap A F b)⁻¹
    refine ⟨1, r, Submonoid.mem_powers _, ?_⟩
    change (r : F)⁻¹ = algebraMap A F 1 * (r : F)⁻¹
    rw [map_one, one_mul]
  · intro z hz
    change ∃ (a b : A) (_ : b ∈ M), z = algebraMap A F a * (algebraMap A F b)⁻¹ at hz
    obtain ⟨a, b, ⟨n, rfl⟩, rfl⟩ := hz
    have hr : (r : F) ≠ 0 := fun h ↦ hn (Subtype.ext h)
    refine ⟨n, ?_⟩
    rw [map_pow]
    change (r : F) ^ n * ((a : F) * ((r : F) ^ n)⁻¹) ∈ A
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hr), mul_one]
    exact a.property

end Subalgebra
