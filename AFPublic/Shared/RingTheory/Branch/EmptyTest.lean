/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import AFPublic.Shared.LinearAlgebra.CechLocalCover

import AFPublic.Shared.LinearAlgebra.CechCubeField

/-! # The local cover for an empty family of tests -/

public section

namespace CechCube

/-- When there are no branch tests, the constant chart and zero correction give a cover. -/
theorem empty_test {K F P : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsEmpty P] {n : ℕ} (S : P → Subring F) (z : P → Fin n → F) (d : ℕ) :
    HasLocalCover K S z d := by
  obtain ⟨R, _, _, e, he⟩ := product_field K F n
  refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ ⊥, fun _ _ ↦ 0, fun p ↦ isEmptyElim p,
    R, inferInstance, inferInstance, e, he, fun _ _ ↦ 0, ?_⟩
  intro y m hm
  refine ⟨0, fun j ↦ ⟨1, hm.isPrime.one_notMem, ?_⟩⟩
  simp only [map_zero, Finset.sum_const_zero, sub_zero, mul_zero]
  exact Subring.zero_mem _

end CechCube
