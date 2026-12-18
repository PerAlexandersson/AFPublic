/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Constant coordinates on a two-term differential -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace LinearMap

variable {k X Y Z : Type*} [Field k]
variable [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
variable [AddCommGroup Z] [Module k Z]

/-- A prescribed splitting identifies the actual kernel and target with the source. -/
def splitKernelEquiv (q : Y →ₗ[k] Z) (s : Z →ₗ[k] Y) (hs : Function.LeftInverse q s) :
    (LinearMap.ker q × Z) ≃ₗ[k] Y where
  toFun x := x.1.val + s x.2
  invFun y := (⟨y - s (q y), by
    change q (y - s (q y)) = 0
    rw [map_sub, hs, sub_self]⟩, q y)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val + s x.2 - s (q (x.1.val + s x.2)) = x.1.val
      rw [map_add, show q x.1.val = 0 from x.1.property, hs, zero_add]
      abel
    · change q (x.1.val + s x.2) = x.2
      rw [map_add, show q x.1.val = 0 from x.1.property, hs, zero_add]
  right_inv y := by change y - s (q y) + s (q y) = y; abel
  map_add' x y := by
    change (x.1.val + y.1.val) + s (x.2 + y.2) = (x.1.val + s x.2) + (y.1.val + s y.2)
    rw [map_add]
    abel
  map_smul' c x := by
    change c • x.1.val + s (c • x.2) = c • (x.1.val + s x.2)
    rw [map_smul, smul_add]

variable (d : X →ₗ[k] Y)

/-- A fixed linear section of the differential onto its actual image. -/
def differentialRangeSection : LinearMap.range d →ₗ[k] X :=
  Classical.choose (d.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)))

/-- The section is a right inverse on the entire image. -/
theorem differentialRangeSection_spec (y : LinearMap.range d) :
    d.rangeRestrict (d.differentialRangeSection y) = y :=
  LinearMap.congr_fun (Classical.choose_spec
    (d.rangeRestrict.exists_rightInverse_of_surjective
      (range_eq_top.mpr (by
        intro z
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩)))) y

/-- The actual source splits into its kernel and its image, with fixed coordinates. -/
def differentialSourceCoordinates : (LinearMap.ker d × LinearMap.range d) ≃ₗ[k] X :=
  ((LinearEquiv.ofEq (LinearMap.ker d) (LinearMap.ker d.rangeRestrict) (by
    ext x
    change d x = 0 ↔ d.rangeRestrict x = 0
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)).prodCongr
      (LinearEquiv.refl k (LinearMap.range d))).trans
    (splitKernelEquiv d.rangeRestrict d.differentialRangeSection d.differentialRangeSection_spec)

variable (q : Y →ₗ[k] Z) (s : Z →ₗ[k] Y) (hs : Function.LeftInverse q s)
variable (hker : LinearMap.ker q = LinearMap.range d)

/-- The target uses the prescribed cokernel section and the same actual image coordinates. -/
def differentialTargetCoordinates : (Z × LinearMap.range d) ≃ₗ[k] Y :=
  (LinearEquiv.prodComm k Z (LinearMap.range d)).trans
    (((LinearEquiv.ofEq (LinearMap.range d) (LinearMap.ker q) hker.symm).prodCongr
      (LinearEquiv.refl k Z)).trans (splitKernelEquiv q s hs))

/-- In the constant source and target decompositions the differential is exactly (h,r) ↦ (0,r). -/
theorem differential_coordinates (x : LinearMap.ker d) (y : LinearMap.range d) :
    d (d.differentialSourceCoordinates (x, y)) =
      d.differentialTargetCoordinates q s hs hker (0, y) := by
  change d (x.val + d.differentialRangeSection y) = y.val + s 0
  rw [map_add, show d x.val = 0 from x.property, map_zero, zero_add, add_zero]
  exact congrArg Subtype.val (d.differentialRangeSection_spec y)

end LinearMap
