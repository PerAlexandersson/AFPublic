/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathModules
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.SimpleBasis
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.Tactic

/-!
# Actual vertex-simple preimages and their dimension maps

## Main declarations

* `PerpendicularBasicPresentation.simpleObject`: actual old perpendicular objects over the simples.
* `PerpendicularBasicPresentation.simpleDimensionMap`: their nonnegative dimension map.
* `PerpendicularBasicPresentation.simpleDimensionMapZ`: its integral extension.
* `PerpendicularBasicPresentation.simpleDimensionMapZ_euler_zero`: the image is Euler orthogonal.

Source: companion revision 6b849680, `models-proposition-1`, the perpendicular dimension lattice.
TauCeti `RepresentationTheory/GrothendieckGroup/Quiver/SimpleBasis.lean`, d91980bd (Apache-2.0),
supplies actual finite vertex-simple modules. We construct maps, not an unproved lattice package:
injectivity, the full integral kernel, the cone converse and enumerative comparison remain separate.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The actual old perpendicular object corresponding to a vertex simple of the new path algebra. -/
def simpleObject (i : P.Vertex) : PerpendicularRepresentation E :=
  (P.perpendicularPathEquivalence hT hQ).inverse.obj (vertexSimpleModuleFG k P.Vertex i)

/-- The equivalence sends the chosen preimage back to the actual vertex simple. -/
def simpleObjectIso (i : P.Vertex) :
    (P.perpendicularPathEquivalence hT hQ).functor.obj (P.simpleObject hT hQ i) ≅
      vertexSimpleModuleFG k P.Vertex i :=
  (P.perpendicularPathEquivalence hT hQ).counitIso.app _

/-- Additive natural dimension transport, with columns the actual old simple dimensions. -/
def simpleDimensionMap : (P.Vertex → ℕ) →+ (Q → ℕ) where
  toFun d v := ∑ i, d i * (P.simpleObject hT hQ i).dimension v
  map_zero' := by ext v; simp
  map_add' d f := by ext v; simp [add_mul, Finset.sum_add_distrib]

/-- Integral transport using the same actual simple dimensions. -/
def simpleDimensionMapZ : (P.Vertex → ℤ) →+ (Q → ℤ) where
  toFun d v := ∑ i, d i * ((P.simpleObject hT hQ i).dimension v : ℤ)
  map_zero' := by ext v; simp
  map_add' d f := by ext v; simp [add_mul, Finset.sum_add_distrib]

/-- Coordinate formula for the actual natural dimension map. -/
theorem simpleDimensionMap_apply (d : P.Vertex → ℕ) (v : Q) :
    P.simpleDimensionMap hT hQ d v = ∑ i, d i * (P.simpleObject hT hQ i).dimension v := by
  rfl

/-- Coordinate formula for its integral extension. -/
theorem simpleDimensionMapZ_apply (d : P.Vertex → ℤ) (v : Q) :
    P.simpleDimensionMapZ hT hQ d v =
      ∑ i, d i * ((P.simpleObject hT hQ i).dimension v : ℤ) := by
  rfl

/-- The integral map extends the natural map exactly, with no rational saturation assumption. -/
theorem simpleDimensionMap_map_nat (d : P.Vertex → ℕ) :
    P.simpleDimensionMapZ hT hQ (fun i ↦ (d i : ℤ)) =
      fun v ↦ (P.simpleDimensionMap hT hQ d v : ℤ) := by
  ext v
  simp only [simpleDimensionMap_apply, simpleDimensionMapZ_apply, Nat.cast_sum, Nat.cast_mul]

/-- Every actual simple preimage is Euler perpendicular to the exceptional source. -/
theorem simpleObject_euler_zero (i : P.Vertex) :
    eulerForm Q (fun v ↦ (e v : ℤ))
      (fun v ↦ ((P.simpleObject hT hQ i).dimension v : ℤ)) = 0 := by
  let S := P.simpleObject hT hQ i
  let := S.hom_zero
  let := S.ext_zero
  have h := finrank_homSpace_sub_finrank_extSpace E S.representation
  simpa only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm

/-- The whole integral image is contained in the actual integral Euler kernel. -/
theorem simpleDimensionMapZ_euler_zero (d : P.Vertex → ℤ) :
    eulerForm Q (fun v ↦ (e v : ℤ)) (P.simpleDimensionMapZ hT hQ d) = 0 := by
  change eulerForm Q (fun v ↦ (e v : ℤ))
    (fun v ↦ ∑ i, d i * ((P.simpleObject hT hQ i).dimension v : ℤ)) = 0
  rw [eulerForm_sum_right]
  simp_rw [eulerForm_mul_right, P.simpleObject_euler_zero hT hQ]
  simp

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
