/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorFreeHomCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveResolution
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor

/-!
# Coordinate powers of the perpendicular generator and finite module presentations

## Main declarations

* `generatorPowerRep`: actual finite coordinate models for powers of the fixed generator.
* `generatorPowerRep_perp`: these powers lie in the actual perpendicular category.
* `generatorPowerHomEquiv`: their Hom modules are the actual finite free modules.
* `exists_generator_module_presentation`: every finite-dimensional end-algebra module
  has a finite free presentation, without a Morita or essential-surjectivity input.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-category paragraph.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- Actual vertex dimensions of a power, without identifying coordinates by cardinality alone. -/
abbrev generatorPowerDimension (n : ℕ) (i : Q) : ℕ :=
  Module.finrank k (Fin n → ∀ v, Fin ((T v).q i) → k)

/-- The selected finite coordinates, with their actual source spaces explicit. -/
def generatorPowerCoordinates (n : ℕ) (i : Q) :
    (Fin n → ∀ v, Fin ((T v).q i) → k) ≃ₗ[k]
      (Fin (generatorPowerDimension E T n i) → k) :=
  finiteVertexCoordinates (V := fun i ↦ Fin n → ∀ v, Fin ((T v).q i) → k) i

/-- A power in the finite-coordinate representation category. -/
def generatorPowerRep (n : ℕ) : CoordRep k Q (generatorPowerDimension E T n) :=
  transport (generatorPowerCoordinates E T n)
    (piRep (fun _ : Fin n ↦ fixedPerpendicularGenerator E T))

/-- The actual module equivalence, retaining the coordinate-change maps. -/
def generatorPowerHomEquiv (n : ℕ) :
    (Fin n → (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ) ≃ₗ[
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ]
      homSpace (fixedPerpendicularGenerator E T) (generatorPowerRep E T n) :=
  (homFreeSumEquiv (fixedPerpendicularGenerator E T) (Fin n)).symm.trans
    (homTargetCoordinateEquiv (fixedPerpendicularGenerator E T)
      (piRep (fun _ : Fin n ↦ fixedPerpendicularGenerator E T))
      (generatorPowerCoordinates E T n))

/-- Actual Hom and Ext vanishings for every coordinate power. -/
theorem generatorPowerRep_perp
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) (n : ℕ) :
    Subsingleton (homSpace E (generatorPowerRep E T n)) ∧
      Subsingleton (extSpace E (generatorPowerRep E T n)) := by
  obtain ⟨hH, hExt⟩ := fixedPerpendicularGenerator_perp E T hT
  let _ := hH
  let _ := hExt
  have hsumH : Subsingleton (homSpace E
      (piRep (fun _ : Fin n ↦ fixedPerpendicularGenerator E T))) :=
    (homSpacePiEquiv E (fun _ : Fin n ↦ fixedPerpendicularGenerator E T)).injective.subsingleton
  have hsumE : Subsingleton (extSpace E
      (piRep (fun _ : Fin n ↦ fixedPerpendicularGenerator E T))) := by
    apply (Module.finrank_zero_iff (R := k)).mp
    rw [finrank_extSpace_pi]
    simp [Module.finrank_zero_of_subsingleton]
  exact perpendicular_transport_coordinates E
    (piRep (fun _ : Fin n ↦ fixedPerpendicularGenerator E T))
    (generatorPowerCoordinates E T n) hsumH hsumE

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- The finite free presentation needed for the essential-surjectivity construction. -/
theorem exists_generator_module_presentation (N : Type) [AddCommGroup N]
    [Module (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [Module k N] [IsScalarTower k
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [FiniteDimensional k N] :
    ∃ (n m : ℕ)
      (p : (Fin n → (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ)
        →ₗ[(representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ] N)
      (d : (Fin m → (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ)
        →ₗ[(representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ]
          (Fin n → (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ)),
      Function.Surjective p ∧ Function.Exact d p := by
  let Γ := (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
  let _ : IsNoetherianRing Γ := IsNoetherianRing.of_finite k Γ
  let _ : Module.Finite Γ N := Module.Finite.of_restrictScalars_finite k Γ N
  let _ : Module.FinitePresentation Γ N := Module.finitePresentation_of_finite Γ N
  exact Module.FinitePresentation.exists_fin' Γ N

end Quiver.RepSpace.Reduction
