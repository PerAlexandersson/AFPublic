/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleHomExt
public import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic

/-! # Constant representatives of the simple-pair Ext bases -/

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

/-- The actual cokernel quotient, followed by the fixed new-arrow coordinates. -/
def simpleExtQuotient (i j : P.Vertex) :
    ArrowMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
      (fun v ↦ Fin ((P.simpleObject hT hQ j).dimension v) → k) →ₗ[k] ((i ⟶ j) → k) :=
  (P.simpleExtCoordinates hT hQ i j).toLinearMap.comp
    (LinearMap.range (homDifferential (P.simpleObject hT hQ i).representation
      (P.simpleObject hT hQ j).representation)).mkQ

/-- The coordinates cover the whole actual Ext space. -/
theorem simpleExtQuotient_surjective (i j : P.Vertex) :
    Function.Surjective (P.simpleExtQuotient hT hQ i j) :=
  (P.simpleExtCoordinates hT hQ i j).surjective.comp (Submodule.mkQ_surjective _)

/-- A fixed linear section, chosen once for each pair of actual simple preimages. -/
def simpleExtLift (i j : P.Vertex) : ((i ⟶ j) → k) →ₗ[k]
    ArrowMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
      (fun v ↦ Fin ((P.simpleObject hT hQ j).dimension v) → k) :=
  Classical.choose ((P.simpleExtQuotient hT hQ i j).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (P.simpleExtQuotient_surjective hT hQ i j)))

/-- The lifted cochains represent their prescribed Ext coordinates exactly. -/
theorem simpleExtQuotient_lift (i j : P.Vertex) (x : (i ⟶ j) → k) :
    P.simpleExtQuotient hT hQ i j (P.simpleExtLift hT hQ i j x) = x :=
  LinearMap.congr_fun (Classical.choose_spec
    ((P.simpleExtQuotient hT hQ i j).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (P.simpleExtQuotient_surjective hT hQ i j)))) x

/-- Pairwise transversality: every cochain is an actual coboundary plus its Ext lift. -/
theorem simpleCochain_decomposition (i j : P.Vertex)
    (z : ArrowMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
      (fun v ↦ Fin ((P.simpleObject hT hQ j).dimension v) → k)) :
    ∃ H, z = homDifferential (P.simpleObject hT hQ i).representation
      (P.simpleObject hT hQ j).representation H +
        P.simpleExtLift hT hQ i j (P.simpleExtQuotient hT hQ i j z) := by
  have hz : z - P.simpleExtLift hT hQ i j (P.simpleExtQuotient hT hQ i j z) ∈
      LinearMap.range (homDifferential (P.simpleObject hT hQ i).representation
        (P.simpleObject hT hQ j).representation) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (P.simpleExtCoordinates hT hQ i j).injective
    rw [map_zero]
    change P.simpleExtQuotient hT hQ i j
      (z - P.simpleExtLift hT hQ i j (P.simpleExtQuotient hT hQ i j z)) = 0
    rw [map_sub, P.simpleExtQuotient_lift, sub_self]
  obtain ⟨H, hH⟩ := hz
  exact ⟨H, eq_add_of_sub_eq hH.symm⟩

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
