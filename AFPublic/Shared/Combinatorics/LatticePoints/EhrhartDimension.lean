/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.Combinatorics.LatticePoints.SimplexGrowth
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
public import AFPublic.Shared.Combinatorics.LatticePoints.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The dimension of a rational polytope is determined by its Ehrhart function

If the Ehrhart function of a nonempty rational polytope `P` is eventually bounded by that of
`P'`, then `dim P ≤ dim P'`. Hence polytopes with equal Ehrhart functions have equal dimension.

## Main declarations

* `RationalPolytope.finrank_vectorSpan_le_of_ehrhart_le`
* `RationalPolytope.finrank_vectorSpan_eq_of_ehrhart_eq`
-/

public section

open Module Filter

namespace RationalPolytope

/-- The dimension of a nonempty rational polytope is monotone in its Ehrhart function. -/
theorem finrank_vectorSpan_le_of_ehrhart_le {M M' : Type*} [Fintype M] [Fintype M']
    (P : RationalPolytope M) (P' : RationalPolytope M') (hne : P.toSet.Nonempty)
    (h : ∀ᶠ n : ℕ in atTop, P.ehrhart n ≤ P'.ehrhart n) :
    finrank ℚ (vectorSpan ℚ P.toSet) ≤ finrank ℚ (vectorSpan ℚ P'.toSet) := by
  obtain ⟨C, hC⟩ := P'.ehrhart_le
  refine LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le P.convex_toSet hne (C := C) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  rw [← (P.finite_intPoints h1).cast_ncard_eq]
  change ((P.ehrhart n : ℕ) : ℕ∞) ≤ _
  exact_mod_cast hn.trans (hC n h1)

/-- Nonempty rational polytopes with equal Ehrhart functions have equal dimension. -/
theorem finrank_vectorSpan_eq_of_ehrhart_eq {M M' : Type*} [Fintype M] [Fintype M']
    (P : RationalPolytope M) (P' : RationalPolytope M') (hne : P.toSet.Nonempty)
    (hne' : P'.toSet.Nonempty) (h : ∀ n : ℕ, 1 ≤ n → P.ehrhart n = P'.ehrhart n) :
    finrank ℚ (vectorSpan ℚ P.toSet) = finrank ℚ (vectorSpan ℚ P'.toSet) :=
  le_antisymm
    (P.finrank_vectorSpan_le_of_ehrhart_le P' hne
      (eventually_atTop.2 ⟨1, fun n hn => (h n hn).le⟩))
    (P'.finrank_vectorSpan_le_of_ehrhart_le P hne'
      (eventually_atTop.2 ⟨1, fun n hn => (h n hn).ge⟩))

end RationalPolytope

end
