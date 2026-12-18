/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularVertexDrop
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGenericHom
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularNaturalCone
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularIntegralKernel
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Assemble all proved numerical and cone fields of the actual perpendicular lattice

## Main declarations

* `PerpendicularBasicPresentation.asPerpendicularQuiver`: the actual finite acyclic quiver.
* `PerpendicularBasicPresentation.latticeData_of_circle`: the circle comparison is the only premise
  beyond the constructed presentation and exceptionality.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
This is a conditional constructor, not a proof of the remaining circle comparison or
`ExistsPerpendicularLattice`. The comparison is not hidden in a new provider Prop.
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

/-- The presented vertices and arrows, with their proved increasing path-count height. -/
def asPerpendicularQuiver : PerpendicularQuiver where
  Vertex := P.Vertex
  quiver := P.quiver
  vertices := Fintype.ofFinite P.Vertex
  arrows := fun _ _ ↦ Fintype.ofFinite _
  height := pathCountHeight P.Vertex
  increasing := P.acyclicBy hT hQ

/-- All five missing lattice properties and both cone directions are now proved for the
constructed presentation. Only the circle comparison remains an explicit premise here. -/
def latticeData_of_circle [IsAlgClosed k] (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E))
    (hCirc : ∀ x y,
      eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0 →
      genericHom x y k = 0 → ∀ M N : ℕ,
      circ k (M • x) (N • y) = circ k (P.simpleDimensionMap hT hQ (M • x))
        (P.simpleDimensionMap hT hQ (N • y))) : PerpendicularLatticeData k e := by
  have hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1 := by
    let := hExt
    have h := finrank_homSpace_sub_finrank_extSpace E E
    simpa only [hEnd, Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
      sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
  exact {
    reduced := P.asPerpendicularQuiver hT hQ
    vertex_drop := P.vertex_drop hT hQ hee
    dimMap := P.simpleDimensionMap hT hQ
    dimMapZ := P.simpleDimensionMapZ hT hQ
    map_nat := P.simpleDimensionMap_map_nat hT hQ
    injective := P.simpleDimensionMapZ_injective hT hQ
    euler_isometry := P.simpleDimensionMapZ_euler_isometry hT hQ
    image_iff_euler_zero := P.simpleDimensionMapZ_image_iff_euler_zero hT hQ hee
    image_nat_iff_perp := by exact P.simpleDimensionMap_image_nat_iff_perp hT hQ he hEnd hExt
    genericHom_map := by exact P.simpleDimensionMap_genericHom hT hQ
    circ_map := hCirc }

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
