/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularQuotientFiltration
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtFamilyComplexComparison
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSemisimpleDegreeZero

/-! # The actual family differential in fixed subcomplex/complement coordinates -/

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

/-- Source coordinates at zero kernel are precisely the pairwise chosen range sections. -/
theorem extSourceCoordinates_right (x y : P.Vertex → ℕ)
    (z : P.semisimpleComplement hT hQ x y) :
    P.extSourceCoordinates hT hQ x y (0, z) =
      P.semisimpleSourceCoordinates hT hQ x y (0, z) := by
  change P.semisimpleSourceCoordinates hT hQ x y
    (P.semisimpleKernelEquiv hT hQ x y 0, z) = _
  rw [map_zero]

/-- The actual old differential of F(X),F(Y) in the two fixed product decompositions. -/
def extComplexDifferential (x y : P.Vertex → ℕ)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    (VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ×
      P.semisimpleComplement hT hQ x y) →ₗ[k]
    (ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ×
      P.semisimpleComplement hT hQ x y) :=
  (P.semisimpleTargetCoordinates hT hQ x y).symm.toLinearMap.comp
    ((homDifferential
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) x +
        FiniteExtFamily.linearPart (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) x X)
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) y +
        FiniteExtFamily.linearPart (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) y Y)).comp
          (P.extSourceCoordinates hT hQ x y).toLinearMap)

/-- The subcomplex block is exactly the new differential, with zero complementary component. -/
theorem extComplexDifferential_left (x y : P.Vertex → ℕ)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k))
    (f : VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    P.extComplexDifferential hT hQ x y X Y (f, 0) = (homDifferential X Y f, 0) := by
  change (P.semisimpleTargetCoordinates hT hQ x y).symm
    (homDifferential _ _ (P.extSourceCoordinates hT hQ x y (f, 0))) = _
  rw [P.extSourceCoordinates_left, FiniteExtFamily.homDifferential_lifts,
    ← P.semisimpleTargetCoordinates_left, LinearEquiv.symm_apply_apply]

/-- The actual quotient block is identity plus the matrix already proved strictly increasing. -/
theorem extComplexDifferential_right (x y : P.Vertex → ℕ)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k))
    (z : P.semisimpleComplement hT hQ x y) :
    (P.extComplexDifferential hT hQ x y X Y (0, z)).2 =
      z + P.quotientPerturbation hT hQ x y X Y z := by
  change ((P.semisimpleTargetCoordinates hT hQ x y).symm
    (homDifferential _ _ (P.extSourceCoordinates hT hQ x y (0, z)))).2 = _
  rw [P.extSourceCoordinates_right, homDifferential_add_arrows,
    P.semisimpleDifferential_coordinates, map_add, LinearEquiv.symm_apply_apply]
  rfl

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
