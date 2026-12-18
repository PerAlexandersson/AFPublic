/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Products of coefficients and derivatives after specialization -/

public section

namespace Derivation.LineFrame

/-- After specializing the coefficients, differentiating a sum with fixed overlap factors
differentiates only its specialized coefficients. -/
theorem specialized_derivative {K F E k : Type} [Field K] [Field F] [Field E] [Field k]
    [Algebra k K] [Algebra K F] [Algebra K E]
    {A : Subalgebra K F} {W : Subring E} {I J : Type} [Fintype I] [Fintype J]
    (a : I → A) (u : I → W) (b : J → A) (v : J → W) (y : A →ₐ[K] K)
    (X : Derivation k K K) (Y : Derivation ℤ E E)
    (he : ∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) (hz : ∀ j, Y (v j : E) = 0) :
    (∑ i, algebraMap K E (y (a i)) * (u i : E)) *
      Y (∑ j, algebraMap K E (y (b j)) * (v j : E)) =
        ∑ p : I × J, (y (a p.1) * X (y (b p.2))) • ((u p.1 : E) * (v p.2 : E)) := by
  have hY (j : J) : Y (algebraMap K E (y (b j)) * (v j : E)) =
      algebraMap K E (X (y (b j))) * (v j : E) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz, he, mul_zero, zero_add, mul_comm]
  rw [map_sum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hY, Algebra.smul_def, map_mul]
  ac_rfl

end Derivation.LineFrame
