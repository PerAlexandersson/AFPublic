/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# Numerical perpendicular lattices

## Main declarations

* `PerpendicularQuiver`: finite acyclic data independent of the paper skeleton.
* `PerpendicularLatticeData`: the numerical DW perpendicular-embedding input.
* `PerpendicularLatticeData.primitive_map`: primitivity descends along the embedding.
* `PerpendicularLatticeData.circ_map_scaled`: preservation under independent dilations.

Source: companion `models-proposition-1` and `moduli-lemma-7`; DW, arXiv:math/0608288v2,
Theorems 2.28 and 2.39; round-12 blueprint §§2b and 5. This packages an input; it does not
construct a perpendicular category or assert DW's theorem. The circle assertion is scoped
to positive pairs, as in DW 2.39(c), and includes their independent dilations. Lattice
membership and membership in the nonnegative dimension cone are different. The latter is
recorded separately by generic Hom/Ext vanishing, not inferred from the integer kernel.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

/-- Finite acyclic quiver data usable by Shared without importing the paper. -/
structure PerpendicularQuiver where
  Vertex : Type
  quiver : Quiver Vertex
  vertices : Fintype Vertex
  arrows : ∀ i j : Vertex, Fintype (i ⟶ j)
  height : Vertex → ℕ
  increasing : IsAcyclicBy height

attribute [instance] PerpendicularQuiver.quiver PerpendicularQuiver.vertices
  PerpendicularQuiver.arrows

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The nonzero primitive natural vectors, with the same convention as the skeleton. -/
def IsPrimitiveDimension (d : Q → ℕ) : Prop :=
  d ≠ 0 ∧ ∀ n : ℕ, (∃ c : Q → ℕ, d = n • c) → n = 1

/-- Euler degree before truncation to natural numbers. -/
def eulerDegree (d : Q → ℕ) : ℤ :=
  1 - eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (d v : ℤ))

/-- The numerical DW input. The circle assertion concerns pairs already in the perpendicular
cone; it makes no assertion about an old source outside that cone. -/
structure PerpendicularLatticeData (k : Type*) [Field k] (e : Q → ℕ) where
  reduced : PerpendicularQuiver
  vertex_drop : Fintype.card reduced.Vertex + 1 = Fintype.card Q
  dimMap : (reduced.Vertex → ℕ) →+ (Q → ℕ)
  dimMapZ : (reduced.Vertex → ℤ) →+ (Q → ℤ)
  map_nat : ∀ d, dimMapZ (fun v ↦ (d v : ℤ)) = fun v ↦ (dimMap d v : ℤ)
  injective : Function.Injective dimMapZ
  euler_isometry : ∀ x y, eulerForm reduced.Vertex x y =
    eulerForm Q (dimMapZ x) (dimMapZ y)
  image_iff_euler_zero : ∀ y, y ∈ Set.range dimMapZ ↔
    eulerForm Q (fun v ↦ (e v : ℤ)) y = 0
  image_nat_iff_perp : ∀ d, d ∈ Set.range dimMap ↔
    genericHom e d k = 0 ∧ genericExt e d k = 0
  genericHom_map : ∀ x y, genericHom x y k = genericHom (dimMap x) (dimMap y) k
  circ_map : ∀ x y,
    eulerForm reduced.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0 →
    genericHom x y k = 0 → ∀ M N : ℕ,
    circ k (M • x) (N • y) = circ k (dimMap (M • x)) (dimMap (N • y))

namespace PerpendicularLatticeData

variable {e : Q → ℕ} (L : PerpendicularLatticeData k e)

theorem dimMap_injective : Function.Injective L.dimMap := by
  intro x y h
  have hz : (fun v ↦ (x v : ℤ)) = fun v ↦ (y v : ℤ) :=
    L.injective (by rw [L.map_nat, L.map_nat, h])
  funext v
  exact_mod_cast congrFun hz v

/-- Actual perpendicular objects lift to natural dimensions, using the separate cone clause.
An integer-lattice preimage alone would not ensure nonnegative coordinates. -/
theorem exists_dim_preimage_of_perp (E : CoordRep k Q e) {b : Q → ℕ}
    (B : CoordRep k Q b) [Subsingleton (homSpace E B)] [Subsingleton (extSpace E B)] :
    ∃ b' : L.reduced.Vertex → ℕ, L.dimMap b' = b := by
  refine (L.image_nat_iff_perp b).mpr ⟨?_, ?_⟩
  · simpa only [Module.finrank_zero_of_subsingleton, Nat.le_zero] using genericHom_le E B
  · simpa only [Module.finrank_zero_of_subsingleton, Nat.le_zero] using genericExt_le E B

theorem euler_map (x y : L.reduced.Vertex → ℕ) :
    eulerForm L.reduced.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) =
      eulerForm Q (fun v ↦ (L.dimMap x v : ℤ)) (fun v ↦ (L.dimMap y v : ℤ)) := by
  rw [L.euler_isometry, L.map_nat, L.map_nat]

theorem degree_map (x : L.reduced.Vertex → ℕ) :
    eulerDegree x = eulerDegree (L.dimMap x) := by
  unfold eulerDegree
  rw [L.euler_map]

/-- A nonzero primitive ambient dimension has a nonzero primitive preimage. -/
theorem primitive_map (x : L.reduced.Vertex → ℕ)
    (hx : IsPrimitiveDimension (L.dimMap x)) : IsPrimitiveDimension x := by
  refine ⟨fun h ↦ hx.1 (by rw [h, map_zero]), ?_⟩
  rintro n ⟨c, hc⟩
  exact hx.2 n ⟨L.dimMap c, by rw [hc, map_nsmul]⟩

/-- The numerical positivity convention is Euler balance and generic Hom zero. -/
theorem positivePair_map_iff (x y : L.reduced.Vertex → ℕ) :
    (eulerForm L.reduced.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0 ∧
      genericHom x y k = 0) ↔
    (eulerForm Q (fun v ↦ (L.dimMap x v : ℤ)) (fun v ↦ (L.dimMap y v : ℤ)) = 0 ∧
      genericHom (L.dimMap x) (L.dimMap y) k = 0) := by
  rw [L.euler_map, L.genericHom_map]

/-- DW coefficient preservation on every independently scaled pair in the cone. -/
theorem circ_map_scaled (x y : L.reduced.Vertex → ℕ) (M N : ℕ)
    (hEuler : eulerForm L.reduced.Vertex
      (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0)
    (hHom : genericHom x y k = 0) :
    circ k (M • x) (N • y) = circ k (M • L.dimMap x) (N • L.dimMap y) := by
  simpa only [map_nsmul] using L.circ_map x y hEuler hHom M N

/-- The undilated positive-pair comparison. -/
theorem circ_map_pair (x y : L.reduced.Vertex → ℕ)
    (hEuler : eulerForm L.reduced.Vertex
      (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0)
    (hHom : genericHom x y k = 0) :
    circ k x y = circ k (L.dimMap x) (L.dimMap y) := by
  simpa only [one_smul] using L.circ_map_scaled x y 1 1 hEuler hHom

/-- The equation of the perpendicular lattice implies balance against the exceptional root. -/
theorem euler_exceptional_map (x : L.reduced.Vertex → ℕ) :
    eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (L.dimMap x v : ℤ)) = 0 := by
  exact (L.image_iff_euler_zero _).mp ⟨fun v ↦ (x v : ℤ), L.map_nat x⟩

theorem vertex_lt : Fintype.card L.reduced.Vertex < Fintype.card Q := by
  have h := L.vertex_drop
  lia

end PerpendicularLatticeData

end Quiver.RepSpace.Reduction
