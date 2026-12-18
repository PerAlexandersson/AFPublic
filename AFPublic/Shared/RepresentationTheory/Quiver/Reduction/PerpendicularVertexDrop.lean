/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularIntegralKernel
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# The actual perpendicular quiver has exactly one fewer vertex

## Main declarations

* `PerpendicularBasicPresentation.augmentedDimensionMap`: add the exceptional direction.
* `PerpendicularBasicPresentation.augmentedDimensionMap_bijective`: an integral decomposition.
* `PerpendicularBasicPresentation.vertex_drop`: the exact vertex count.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph;
blueprint issue142-7602757830, equations (13)--(14). An actual integral linear equivalence
proves the count; no rank-of-kernel or saturated-image provider is assumed.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The actual simple-dimension map with the exceptional direction adjoined. -/
def augmentedDimensionMap : (ℤ × (P.Vertex → ℤ)) →ₗ[ℤ] (Q → ℤ) where
  toFun p := p.1 • (fun v ↦ (e v : ℤ)) + P.simpleDimensionMapZ hT hQ p.2
  map_add' p q := by
    change (p.1 + q.1) • (fun v ↦ (e v : ℤ)) + P.simpleDimensionMapZ hT hQ (p.2 + q.2) = _
    rw [add_smul, map_add]
    abel
  map_smul' c p := by
    change (c * p.1) • (fun v ↦ (e v : ℤ)) + P.simpleDimensionMapZ hT hQ (c • p.2) = _
    rw [map_zsmul, smul_add, smul_smul]
    rfl

/-- Self-Euler one splits off exactly the exceptional coordinate, integrally. -/
theorem augmentedDimensionMap_bijective
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1) :
    Function.Bijective (P.augmentedDimensionMap hT hQ) := by
  constructor
  · rintro ⟨c, x⟩ ⟨d, y⟩ h
    have hE := congrArg (eulerForm Q (fun v ↦ (e v : ℤ))) h
    change eulerForm Q (fun v ↦ (e v : ℤ))
      (c • (fun v ↦ (e v : ℤ)) + P.simpleDimensionMapZ hT hQ x) =
        eulerForm Q (fun v ↦ (e v : ℤ))
          (d • (fun v ↦ (e v : ℤ)) + P.simpleDimensionMapZ hT hQ y) at hE
    simp only [Pi.smul_def, smul_eq_mul] at hE
    simp only [eulerForm_add_right, eulerForm_mul_right, hee, mul_one,
      P.simpleDimensionMapZ_euler_zero hT hQ, add_zero] at hE
    have hD : P.simpleDimensionMapZ hT hQ x = P.simpleDimensionMapZ hT hQ y := by
      apply add_left_cancel (a := c • (fun v ↦ (e v : ℤ)))
      simpa only [augmentedDimensionMap, LinearMap.coe_mk, AddHom.coe_mk, hE] using h
    exact Prod.ext hE (P.simpleDimensionMapZ_injective hT hQ hD)
  · intro y
    let π := exceptionalProjection (fun v ↦ (e v : ℤ))
    have hker : eulerForm Q (fun v ↦ (e v : ℤ)) (π y) = 0 :=
      exceptionalProjection_perpendicular _ y hee
    obtain ⟨x, hx⟩ := (P.simpleDimensionMapZ_image_iff_euler_zero hT hQ hee (π y)).mpr hker
    refine ⟨⟨eulerForm Q (fun v ↦ (e v : ℤ)) y, x⟩, ?_⟩
    change eulerForm Q (fun v ↦ (e v : ℤ)) y • (fun v ↦ (e v : ℤ)) +
      P.simpleDimensionMapZ hT hQ x = y
    rw [hx]
    change eulerForm Q (fun v ↦ (e v : ℤ)) y • (fun v ↦ (e v : ℤ)) +
      (y - eulerForm Q (fun v ↦ (e v : ℤ)) y • (fun v ↦ (e v : ℤ))) = y
    abel

include hT hQ in
/-- The actual presented quiver has exactly one fewer vertex than the old quiver. -/
theorem vertex_drop
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1) :
    Fintype.card P.Vertex + 1 = Fintype.card Q := by
  let η := LinearEquiv.ofBijective (P.augmentedDimensionMap hT hQ)
    (P.augmentedDimensionMap_bijective hT hQ hee)
  have h := η.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  lia

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
