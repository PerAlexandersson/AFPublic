/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A pinned column from a normalized kernel vector -/

public section

namespace Matrix

/-- After replacing one row by a coordinate functional, the corresponding
adjugate column specializes to the normalized kernel vector times its cofactor. -/
theorem map_pinned_column {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (i j : I) (φ : R →+* S) (x : I → S)
    (h : (M.map φ) *ᵥ x = 0) (hx : x j = 1) (r : I) :
    φ ((M.updateRow i (Pi.single j 1)).adjugate r i) = φ (M.adjugate j i) * x r := by
  let H := M.updateRow i (Pi.single j (1 : R))
  have hrow : φ ∘ Pi.single j (1 : R) = Pi.single j (1 : S) := by
    rw [← φ.map_one]
    exact (Pi.single_op (fun _ ↦ φ) (fun _ ↦ φ.map_zero) j (1 : R)).symm
  have hH : H.map φ *ᵥ x = Pi.single i 1 := by
    change (M.updateRow i (Pi.single j (1 : R))).map φ *ᵥ x =
      Function.update (0 : I → S) i 1
    rw [map_updateRow, hrow, updateRow_mulVec, h, single_dotProduct, one_mul, hx]
  have hdet : (H.map φ).det = φ (M.adjugate j i) := by
    rw [adjugate_apply]
    exact (φ.map_det H).symm
  have hcol : (H.map φ).adjugate *ᵥ Pi.single i 1 = φ (M.adjugate j i) • x := by
    rw [← hH, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, hdet]
  rw [mulVec_single_one] at hcol
  have hA : H.adjugate.map φ = (H.map φ).adjugate := φ.map_adjugate H
  change (H.adjugate.map φ) r i = _
  rw [hA]
  exact congrFun hcol r

end Matrix
