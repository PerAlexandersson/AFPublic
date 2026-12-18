/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularExtComplexDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomComplexTransport
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DifferentialDeterminantCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExtFamily

/-! # Constant-unit Schofield comparison for the actual affine Ext family -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- A single nonzero constant relates the determinants for both independently varying arguments. -/
theorem affineExtFamily_schofieldDet (x y : P.Vertex → ℕ)
    (τ : AIdx x y ≃ VIdx x y)
    (σ : AIdx (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ y) ≃
      VIdx (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ y)) :
    ∃ u : kˣ, ∀ (X : CoordRep k P.Vertex x) (Y : CoordRep k P.Vertex y),
      schofieldDet σ (P.affineExtFamily hT hQ x X) (P.affineExtFamily hT hQ y Y) =
        (u : k) * schofieldDet τ X Y := by
  classical
  let d := P.extFamilyDimensions hT hQ
  let S := P.extFamilySimples hT hQ
  let ξ := P.simpleExtLift hT hQ
  let sx : ∀ v, FiniteExtFamily.Space (k := k) d x v ≃ₗ[k]
      (Fin (P.simpleDimensionMap hT hQ x v) → k) := FiniteExtFamily.coordinates d x
  let sy : ∀ v, FiniteExtFamily.Space (k := k) d y v ≃ₗ[k]
      (Fin (P.simpleDimensionMap hT hQ y v) → k) := FiniteExtFamily.coordinates d y
  let V := vertexTransportEquiv sx sy
  let A := arrowTransportEquiv sx sy
  let s := (((schofieldArrowVertexEquiv (k := k) τ).prodCongr
    (LinearEquiv.refl k (P.semisimpleComplement hT hQ x y))).trans
      (P.extSourceCoordinates hT hQ x y)).trans V
  let t := (P.semisimpleTargetCoordinates hT hQ x y).trans A
  obtain ⟨u, hu⟩ := LinearEquiv.differentialDeterminant_unit s t
    (schofieldArrowVertexEquiv (k := k) σ) (LinearEquiv.refl k _)
  refine ⟨u, fun X Y ↦ ?_⟩
  have hud := hu (homDifferential
    (P.affineExtFamily hT hQ x X) (P.affineExtFamily hT hQ y Y))
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
    LinearMap.id_comp] at hud
  rw [schofieldDet_eq_arrow_det, hud]
  congr 1
  rw [← P.extComplexDeterminant hT hQ (P.acyclicBy hT hQ) x y τ X Y]
  apply congrArg LinearMap.det
  refine LinearMap.ext fun z ↦ ?_
  let H := P.extSourceCoordinates hT hQ x y
    ((schofieldArrowVertexEquiv τ).prodCongr (LinearEquiv.refl k _) z)
  have hd := homDifferential_transport sx sy
    (FiniteExtFamily.base d S x + FiniteExtFamily.linearPart d ξ x X)
    (FiniteExtFamily.base d S y + FiniteExtFamily.linearPart d ξ y Y) H
  have hc := congrArg (fun Z ↦ (P.semisimpleTargetCoordinates hT hQ x y).symm (A.symm Z)) hd
  change (P.semisimpleTargetCoordinates hT hQ x y).symm
      (A.symm (homDifferential
        (transport sx (FiniteExtFamily.base d S x + FiniteExtFamily.linearPart d ξ x X))
        (transport sy (FiniteExtFamily.base d S y + FiniteExtFamily.linearPart d ξ y Y)) (V H))) =
    (P.semisimpleTargetCoordinates hT hQ x y).symm
      (A.symm (A (homDifferential
        (FiniteExtFamily.base d S x + FiniteExtFamily.linearPart d ξ x X)
        (FiniteExtFamily.base d S y + FiniteExtFamily.linearPart d ξ y Y) H))) at hc
  rw [A.symm_apply_apply] at hc
  exact hc

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
