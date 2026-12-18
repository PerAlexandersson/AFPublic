/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Products of coefficients and derivatives on a chart overlap -/

public section

namespace Derivation.LineFrame

/-- When a derivation kills the overlap factors, a product with a derivative expands into
products of overlap factors with differentiated coefficients. -/
theorem product_derivative {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F]
    [Algebra F E] {A : Subalgebra K F} {W : Subring E} {I J : Type} [Fintype I] [Fintype J]
    (a : I → A) (u : I → W) (b : J → A) (v : J → W)
    (X : Derivation ℤ F F) (Y : Derivation ℤ E E)
    (he : ∀ z, Y (algebraMap F E z) = algebraMap F E (X z)) (hz : ∀ z ∈ W, Y z = 0) :
    (∑ i, algebraMap F E (a i : F) * (u i : E)) *
      Y (∑ j, algebraMap F E (b j : F) * (v j : E)) =
        ∑ p : I × J, algebraMap F E ((a p.1 : F) * X (b p.2 : F)) *
          ((u p.1 : E) * (v p.2 : E)) := by
  have hY (j : J) : Y (algebraMap F E (b j : F) * (v j : E)) =
      algebraMap F E (X (b j : F)) * (v j : E) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz _ (v j).property, he,
      mul_zero, zero_add, mul_comm]
  rw [map_sum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hY, map_mul]
  ac_rfl

end Derivation.LineFrame
