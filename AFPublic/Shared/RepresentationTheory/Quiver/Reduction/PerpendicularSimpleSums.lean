/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveResolution

/-!
# Actual perpendicular objects for every dimension in the natural simple cone

## Main declarations

* `PerpendicularBasicPresentation.simpleSumRep`: a coordinate object of the transported dimension.
* `PerpendicularBasicPresentation.simpleSumRep_perp`: its two actual perpendicular vanishings.
* `PerpendicularBasicPresentation.simpleDimensionMap_generic_perp`: one direction of the cone claim.

Source: companion revision 6b849680, `models-proposition-1`, the perpendicular nonnegative cone.
We construct the objects by finite direct sums of actual simple preimages. The converse cone
assertion still needs composition-series dimension transport; it is not assumed here.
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

/-- The actual vertex spaces of the sum of d(i) copies of the old simple preimage at i. -/
abbrev simpleSumSpace (d : P.Vertex → ℕ) (v : Q) :=
  ∀ i : P.Vertex, Fin (d i) → Fin ((P.simpleObject hT hQ i).dimension v) → k

/-- The actual finite coordinates, with rank equal to the constructed natural dimension map. -/
def simpleSumCoordinates (d : P.Vertex → ℕ) (v : Q) :
    P.simpleSumSpace hT hQ d v ≃ₗ[k] (Fin (P.simpleDimensionMap hT hQ d v) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp [simpleSumSpace, Module.finrank_pi_fintype, simpleDimensionMap_apply])

/-- The actual sum in precisely the advertised finite dimension, with its coordinate changes. -/
def simpleSumRep (d : P.Vertex → ℕ) : CoordRep k Q (P.simpleDimensionMap hT hQ d) :=
  transport (P.simpleSumCoordinates hT hQ d)
    (piRep (fun i : P.Vertex ↦ piRep
      (fun _ : Fin (d i) ↦ (P.simpleObject hT hQ i).representation)))

/-- Hom and Ext vanish for this actual finite sum, before and after the coordinate change. -/
theorem simpleSumRep_perp (d : P.Vertex → ℕ) :
    Subsingleton (homSpace E (P.simpleSumRep hT hQ d)) ∧
      Subsingleton (extSpace E (P.simpleSumRep hT hQ d)) := by
  let S := fun i : P.Vertex ↦ P.simpleObject hT hQ i
  let B := fun i : P.Vertex ↦ piRep (fun _ : Fin (d i) ↦ (S i).representation)
  have hH (i : P.Vertex) : Subsingleton (homSpace E (B i)) := by
    let := (S i).hom_zero
    exact (homSpacePiEquiv E (fun _ : Fin (d i) ↦ (S i).representation)).injective.subsingleton
  have hExt (i : P.Vertex) : Subsingleton (extSpace E (B i)) :=
    subsingleton_extSpace_pi E _ (fun _ ↦ (S i).ext_zero)
  have hsumH : Subsingleton (homSpace E (piRep B)) := by
    let := hH
    exact (homSpacePiEquiv E B).injective.subsingleton
  have hsumExt : Subsingleton (extSpace E (piRep B)) := subsingleton_extSpace_pi E B hExt
  exact perpendicular_transport_coordinates E (piRep B)
    (P.simpleSumCoordinates hT hQ d) hsumH hsumExt

/-- Every natural dimension in the constructed image has actual generic Hom and Ext zero.
No integral-lattice preimage is mistaken for a nonnegative one. -/
theorem simpleDimensionMap_generic_perp (d : P.Vertex → ℕ) :
    genericHom e (P.simpleDimensionMap hT hQ d) k = 0 ∧
      genericExt e (P.simpleDimensionMap hT hQ d) k = 0 := by
  obtain ⟨hH, hExt⟩ := P.simpleSumRep_perp hT hQ d
  let := hH
  let := hExt
  constructor
  · have h := genericHom_le E (P.simpleSumRep hT hQ d)
    simpa only [Module.finrank_zero_of_subsingleton, Nat.le_zero] using h
  · have h := genericExt_le E (P.simpleSumRep hT hQ d)
    simpa only [Module.finrank_zero_of_subsingleton, Nat.le_zero] using h

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
