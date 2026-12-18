/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Combining corrections for a finite set of directions -/

public section

namespace CechCube

/-- Linear combinations of corrections remain regular on the same product chart. -/
theorem mixed_corrections {K F R H : Type} [Field K] [Field F] [Field R]
    [Algebra K F] [Algebra K R] [Fintype H] {n : ℕ} (e : Fin n → F →ₐ[K] R)
    (B : Subalgebra K R) (h : H → Fin n → F) (t : H → R) (b : H → K)
    (hh : ∀ i, t i - ∑ r, e r (h i r) ∈ B) :
    (∑ i, algebraMap K R (b i) * t i) -
      ∑ r, e r (∑ i, algebraMap K F (b i) * h i r) ∈ B := by
  have he : (∑ i, algebraMap K R (b i) * t i) -
      (∑ r, e r (∑ i, algebraMap K F (b i) * h i r)) =
      ∑ i, algebraMap K R (b i) * (t i - ∑ r, e r (h i r)) := by
    simp only [map_sum, map_mul, AlgHom.commutes, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [he]
  exact B.sum_mem fun i _ ↦ B.mul_mem (B.algebraMap_mem _) (hh i)

/-- The negative logarithmic velocity distributes over a linear combination. -/
theorem velocity_expansion {K F H : Type} [Field K] [Field F] [Algebra K F] [Fintype H]
    (v x : F) (Z : H → F) (b : H → K) (hv : v = ∑ i, algebraMap K F (b i) * Z i) :
    -(v / x) = ∑ i, algebraMap K F (b i) * -(Z i / x) := by
  simp only [hv, Finset.sum_div, mul_div_assoc, mul_neg, Finset.sum_neg_distrib]

end CechCube
