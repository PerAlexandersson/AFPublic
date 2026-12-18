/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnecting
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SplitDifferentialCoordinates
import Mathlib.Tactic

/-! # Fixed diagonal splittings for the actual connecting block -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q]
variable {U C : Q → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]

/-- Fixed representatives of self Ext, chosen before any extension parameters. -/
@[expose] def selfExtSection (A : RepSpace k Q U) :
    extSpace A A →ₗ[k] ArrowMaps k Q U U :=
  Classical.choose ((LinearMap.range (homDifferential A A)).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)))

/-- The representatives project to the prescribed self Ext class. -/
theorem selfExtSection_spec (A : RepSpace k Q U) (x : extSpace A A) :
    (LinearMap.range (homDifferential A A)).mkQ (selfExtSection A x) = x :=
  LinearMap.congr_fun (Classical.choose_spec
    ((LinearMap.range (homDifferential A A)).mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)))) x

/-- The codomain splitting depends only on the fixed diagonal representation. -/
@[expose] def selfExtCoordinates (A : RepSpace k Q U) :
    (extSpace A A × LinearMap.range (homDifferential A A)) ≃ₗ[k] ArrowMaps k Q U U :=
  (homDifferential A A).differentialTargetCoordinates
    (LinearMap.range (homDifferential A A)).mkQ (selfExtSection A)
    (selfExtSection_spec A) (Submodule.ker_mkQ _)

/-- The first coordinate is the actual cokernel class, with its sign unchanged. -/
theorem selfExtCoordinates_fst (A : RepSpace k Q U) (y : ArrowMaps k Q U U) :
    ((selfExtCoordinates A).symm y).1 =
      (LinearMap.range (homDifferential A A)).mkQ y := rfl

/-- The off-diagonal residual coefficient is `h ↦ [ξ h_source]`. -/
theorem targetConnecting_eq_residual (A : RepSpace k Q U) (B : RepSpace k Q C)
    (ξ : ArrowMaps k Q C U) (h : homSpace A B) :
    ((selfExtCoordinates A).symm (targetExtensionDifferential ξ h.val)).1 =
      targetConnectingLinear A B ξ h := by
  rw [selfExtCoordinates_fst]
  rfl

/-- In fixed diagonal coordinates the actual extension Hom differential has
identity regular blocks. Its only residual dependence is the connecting block.
The unrestricted extension cochain `ξ` is not used in choosing any equivalence. -/
theorem targetExtension_constant_coordinates (A : RepSpace k Q U) (B : RepSpace k Q C)
    (ξ : ArrowMaps k Q C U) (h : homSpace A A)
    (r : LinearMap.range (homDifferential A A)) (g : homSpace A B)
    (t : LinearMap.range (homDifferential A B)) (i j : Q) (a : i ⟶ j) :
    let f := (homDifferential A A).differentialSourceCoordinates (h, r)
    let v := (homDifferential A B).differentialSourceCoordinates (g, t)
    homDifferential A (upperBlockRep A B ξ) (fun i => (f i).prod (v i)) i j a =
      (selfExtCoordinates A
        ((0, r) + (selfExtCoordinates A).symm (targetExtensionDifferential ξ v)) i j a).prod
          (t.val i j a) := by
  dsimp only
  rw [homDifferential_targetExtension]
  have h₁ := (homDifferential A A).differential_coordinates
    (LinearMap.range (homDifferential A A)).mkQ (selfExtSection A)
    (selfExtSection_spec A) (Submodule.ker_mkQ _) h r
  have h₂ : homDifferential A B
      ((homDifferential A B).differentialSourceCoordinates (g, t)) = t.val := by
    change homDifferential A B
      (g.val + (homDifferential A B).differentialRangeSection t) = t.val
    rw [map_add, show homDifferential A B g.val = 0 from g.property, zero_add]
    exact congrArg Subtype.val ((homDifferential A B).differentialRangeSection_spec t)
  rw [h₂]
  rw [map_add, LinearEquiv.apply_symm_apply]
  rw [h₁]
  rfl

end Quiver.RepSpace
