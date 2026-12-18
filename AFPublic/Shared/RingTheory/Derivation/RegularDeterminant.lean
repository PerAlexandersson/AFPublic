/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.RegularAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import all AFPublic.Shared.RingTheory.Derivation.RegularAlternating
import all AFPublic.Shared.RingTheory.Derivation.RegularForm

/-! # Determinants of regular forms -/

namespace Derivation

open scoped BigOperators

/-- A finite sum of determinants of regular forms is a regular alternating form. -/
public theorem exists_regular_determinant {k K J : Type} [Field k] [Field K]
    [Algebra k K] [Fintype J] {n : ℕ}
    (α : J → Fin n → Module.Dual K (Derivation ℤ K K))
    (h : ∀ j r, RegularForm k (α j r)) :
    ∃ ω : (Derivation ℤ K K) [⋀^Fin n]→ₗ[K] K, RegularAlternating k ω ∧
      ∀ X, ω X = ∑ j, (Matrix.of fun i l ↦ α j l (X i)).det := by
  let θ (j : J) : (Derivation ℤ K K) [⋀^Fin n]→ₗ[K] K :=
    Matrix.detRowAlternating.compLinearMap (LinearMap.pi (α j))
  let ω := ∑ j, θ j
  have hω (X : Fin n → Derivation ℤ K K) :
      ω X = ∑ j, (Matrix.of fun i l ↦ α j l (X i)).det := by
    let ev : ((Derivation ℤ K K) [⋀^Fin n]→ₗ[K] K) →+ K :=
      { toFun := fun f ↦ f X
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    calc
      ω X = ∑ j, θ j X := map_sum ev θ Finset.univ
      _ = ∑ j, (Matrix.of fun i l ↦ α j l (X i)).det := rfl
  refine ⟨ω, ?_, hω⟩
  intro S _ _ X hX hs
  rw [hω]
  apply S.sum_mem
  intro j _
  let M : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun i l ↦ ⟨α j l (X i), h j l S (X i) (hX i) (hs i)⟩
  have hdet := S.val.map_det M
  change (M.det : K) = (Matrix.of fun i l ↦ α j l (X i)).det at hdet
  rw [← hdet]
  exact M.det.property

end Derivation
