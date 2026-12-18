/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import AFPublic.Shared.LinearAlgebra.TensorCoefficientDetection

/-! # Detecting zero tensors by pairs of linear functionals -/

public section

open scoped TensorProduct

namespace TensorProduct

/-- A tensor vanishes if every pair of linear functionals kills its scalar contraction. -/
theorem eq_zero_of_dual_pair {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    {t : V ⊗[L] V}
    (h : ∀ f g : V →ₗ[L] L, TensorProduct.lift ((LinearMap.mul L L).compl₁₂ f g) t = 0) :
    t = 0 := by
  obtain ⟨_, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  apply (sum_tmul_eq_zero_iff a b).mpr
  intro f g
  simpa only [map_sum, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using h f g

end TensorProduct
