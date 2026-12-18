/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Constant determinant factors from a filtered acyclic quotient -/

@[expose] public section

namespace Matrix

variable {R I J H : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable [LinearOrder H]

/-- A filtration-diagonal differential has the same determinant after a strictly
filtration-increasing perturbation. No field or invertibility hypothesis is needed. -/
theorem det_add_strictly_increasing (B N : Matrix I I R) (height : I → H)
    (hB : ∀ i j, height i ≠ height j → B i j = 0)
    (hN : ∀ i j, height i ≤ height j → N i j = 0) : (B + N).det = B.det := by
  classical
  let h : I → Hᵒᵈ := fun i ↦ OrderDual.toDual (height i)
  have hBT : B.BlockTriangular h := by
    intro i j hij
    change height i < height j at hij
    exact hB i j hij.ne
  have hBNT : (B + N).BlockTriangular h := by
    intro i j hij
    change height i < height j at hij
    simp only [Matrix.add_apply, hB i j hij.ne, hN i j hij.le, add_zero]
  rw [hBNT.det, hBT.det]
  apply Finset.prod_congr rfl
  intro a _
  congr 1
  ext i j
  have hij : height i.val = height j.val := i.property.trans j.property.symm
  change B i.val j.val + N i.val j.val = B i.val j.val
  rw [hN _ _ hij.le, add_zero]

variable [Fintype J] [DecidableEq J]

/-- A fixed subcomplex and a filtered acyclic quotient give an exact determinant identity.
The off-diagonal block may vary freely. -/
theorem det_subcomplex_filtered_quotient (A : Matrix J J R) (C : Matrix J I R)
    (B N : Matrix I I R) (height : I → H)
    (hB : ∀ i j, height i ≠ height j → B i j = 0)
    (hN : ∀ i j, height i ≤ height j → N i j = 0) :
    (Matrix.fromBlocks A C 0 (B + N)).det = A.det * B.det := by
  rw [Matrix.det_fromBlocks_zero₂₁, det_add_strictly_increasing B N height hB hN]

end Matrix
