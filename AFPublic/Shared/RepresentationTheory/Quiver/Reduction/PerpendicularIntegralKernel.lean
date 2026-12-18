/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.IntegralPathBasis
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry

/-!
# The full integral Euler kernel is the actual simple-dimension image

## Main declarations

* `universalProjective_dimension_add`: actual extension dimensions.
* `universalProjective_dimension_projection`: actual projective dimensions under Euler projection.
* `PerpendicularBasicPresentation.simpleDimensionMapZ_image_iff_euler_zero`: the full kernel.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph;
blueprint issue142-7602757830, equations (12)--(13). The integral projection and path basis
prove surjectivity onto the full kernel, with no rational saturation argument.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual extension's old dimensions are the sum of its projective and exceptional parts. -/
theorem universalProjective_dimension_add {height : Q → ℕ} (hQ : IsAcyclicBy height) (v : Q) :
    (fun w ↦ ((T v).q w : ℤ)) =
      pathDimensionZ Q v + ((T v).multiplicity : ℤ) • (fun w ↦ (e w : ℤ)) := by
  let _ (w : Q) : Finite (_root_.Quiver.Path v w) := finite_paths_of_height hQ v w
  ext w
  have hbase : Module.finrank k ((T v).subobject.carrier w) =
      Nat.card (_root_.Quiver.Path v w) := by
    rw [((T v).base w).finrank_eq]
    simp [Nat.card_eq_fintype_card]
  have hquot : Module.finrank k ((Fin ((T v).q w) → k) ⧸ (T v).subobject.carrier w) =
      (T v).multiplicity * e w := by
    rw [((T v).quotientBasis w).finrank_eq]
    simp [Module.finrank_pi_fintype]
  have hd := ((T v).subobject.carrier w).finrank_quotient_add_finrank
  rw [hquot, hbase] at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  change ((T v).q w : ℤ) = Nat.card (_root_.Quiver.Path v w) + (T v).multiplicity * (e w : ℤ)
  exact_mod_cast hd.symm.trans (Nat.add_comm _ _)

/-- Perpendicularity and self-Euler one identify the actual extension dimension with the
integral projection of the old vertex-projective dimension. -/
theorem universalProjective_dimension_projection
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hee : eulerForm Q (fun w ↦ (e w : ℤ)) (fun w ↦ (e w : ℤ)) = 1) (v : Q) :
    exceptionalProjection (fun w ↦ (e w : ℤ)) (pathDimensionZ Q v) =
      fun w ↦ ((T v).q w : ℤ) := by
  have hd := universalProjective_dimension_add E T hQ v
  let := (hT v).1
  let := (hT v).2
  have hz := finrank_homSpace_sub_finrank_extSpace E (T v).total
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hz
  rw [hd, eulerForm_add_right] at hz
  simp only [Pi.smul_def, smul_eq_mul] at hz
  rw [eulerForm_mul_right, hee, mul_one] at hz
  ext w
  have hdw := congrFun hd w
  change Nat.card (_root_.Quiver.Path v w) -
    eulerForm Q (fun w ↦ (e w : ℤ)) (pathDimensionZ Q v) * (e w : ℤ) = (T v).q w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pathDimensionZ] at hdw
  nlinarith

namespace PerpendicularBasicPresentation

variable {E T} (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The full integral Euler kernel, not just its rational span, is the constructed image. -/
theorem simpleDimensionMapZ_image_iff_euler_zero
    (hee : eulerForm Q (fun w ↦ (e w : ℤ)) (fun w ↦ (e w : ℤ)) = 1) (y : Q → ℤ) :
    y ∈ Set.range (P.simpleDimensionMapZ hT hQ) ↔ eulerForm Q (fun w ↦ (e w : ℤ)) y = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    exact P.simpleDimensionMapZ_euler_zero hT hQ x
  · intro hy
    let _ (a b : Q) : Finite (_root_.Quiver.Path a b) := finite_paths_of_height hQ a b
    let D := P.simpleDimensionMapZ hT hQ
    let π := exceptionalProjection (fun w ↦ (e w : ℤ))
    have hp (v : Q) : π (pathDimensionZ Q v) ∈ Set.range D := by
      let V := vertexEvaluationProjective E T hT hQ v
      refine ⟨fun i ↦ (P.transportDimension hT hQ V.asObject i : ℤ), ?_⟩
      rw [universalProjective_dimension_projection E T hT hQ hee]
      exact P.simpleDimensionMapZ_transportDimension hT hQ V.asObject
    have hspan : y = ∑ v, eulerForm Q y (Pi.single v 1) • pathDimensionZ Q v := by
      ext v
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (pathDimensionZ_expansion y) v
    have hpy : π y ∈ Set.range D := by
      rw [hspan, map_sum]
      refine D.range.sum_mem fun v _ ↦ ?_
      rw [map_smul]
      exact D.range.zsmul_mem (hp v) _
    rwa [exceptionalProjection_fixed _ _ hy] at hpy

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
