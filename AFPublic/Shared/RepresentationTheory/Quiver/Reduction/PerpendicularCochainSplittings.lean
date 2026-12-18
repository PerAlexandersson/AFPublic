/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularExtRepresentatives
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SplitDifferentialCoordinates
import Mathlib.Tactic

/-! # Fixed splittings of the actual simple-pair Hom differentials -/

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

/-- The kernel of the prescribed Ext coordinates is exactly the actual differential image. -/
theorem simpleExtQuotient_ker (i j : P.Vertex) :
    LinearMap.ker (P.simpleExtQuotient hT hQ i j) =
      LinearMap.range (homDifferential (P.simpleObject hT hQ i).representation
        (P.simpleObject hT hQ j).representation) := by
  ext z
  change P.simpleExtQuotient hT hQ i j z = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨H, hH⟩ := P.simpleCochain_decomposition hT hQ i j z
    rw [hz, map_zero, add_zero] at hH
    exact ⟨H, hH.symm⟩
  · rintro ⟨H, rfl⟩
    have hz : (LinearMap.range (homDifferential (P.simpleObject hT hQ i).representation
        (P.simpleObject hT hQ j).representation)).mkQ
          (homDifferential (P.simpleObject hT hQ i).representation
            (P.simpleObject hT hQ j).representation H) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨H, rfl⟩
    change P.simpleExtCoordinates hT hQ i j
      ((LinearMap.range (homDifferential (P.simpleObject hT hQ i).representation
        (P.simpleObject hT hQ j).representation)).mkQ
          (homDifferential (P.simpleObject hT hQ i).representation
            (P.simpleObject hT hQ j).representation H)) = 0
    rw [hz, map_zero]

/-- The actual simple-pair differential, fixed independently of varying multiplicities. -/
abbrev simpleDifferential (i j : P.Vertex) :=
  homDifferential (P.simpleObject hT hQ i).representation
    (P.simpleObject hT hQ j).representation

/-- A fixed kernel/image decomposition on the source of each actual simple-pair complex. -/
def simpleSourceCoordinates (i j : P.Vertex) :
    (LinearMap.ker (P.simpleDifferential hT hQ i j) ×
      LinearMap.range (P.simpleDifferential hT hQ i j)) ≃ₗ[k]
        VertexMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
          (fun v ↦ Fin ((P.simpleObject hT hQ j).dimension v) → k) :=
  (P.simpleDifferential hT hQ i j).differentialSourceCoordinates

/-- The target splitting retains exactly the prescribed Ext representatives. -/
def simpleTargetCoordinates (i j : P.Vertex) :
    (((i ⟶ j) → k) × LinearMap.range (P.simpleDifferential hT hQ i j)) ≃ₗ[k]
      ArrowMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
        (fun v ↦ Fin ((P.simpleObject hT hQ j).dimension v) → k) :=
  (P.simpleDifferential hT hQ i j).differentialTargetCoordinates
    (P.simpleExtQuotient hT hQ i j) (P.simpleExtLift hT hQ i j)
    (P.simpleExtQuotient_lift hT hQ i j) (P.simpleExtQuotient_ker hT hQ i j)

/-- In the fixed coordinates every complementary differential is literally identity. -/
theorem simpleDifferential_coordinates (i j : P.Vertex)
    (f : LinearMap.ker (P.simpleDifferential hT hQ i j))
    (z : LinearMap.range (P.simpleDifferential hT hQ i j)) :
    P.simpleDifferential hT hQ i j (P.simpleSourceCoordinates hT hQ i j (f, z)) =
      P.simpleTargetCoordinates hT hQ i j (0, z) :=
  (P.simpleDifferential hT hQ i j).differential_coordinates _ _ _ _ f z

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
