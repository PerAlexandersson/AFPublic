/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalProjectiveDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectivePerpendicularLattice
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularLatticeAssembly
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveConstruction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions

/-!
# Perpendicular existence reduced to the nonprojective circle comparison

## Main declarations

* `existsPerpendicularLattice_of_presentation_circle`: the general exceptional/projective
  branch is proved; only the raw circle comparison for the actual presentation is an argument.

Source: companion revision 6b849680, `models-proposition-1`; DW Theorems 2.28 and 2.39.
The remaining comparison is scoped to the actual simple-dimension map, before a full lattice
is assembled. A family interface already requiring that lattice would be circular here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Full exceptional existence, conditional only on the remaining raw circle comparison.
The projective branch is discharged by actual zero-support deletion. -/
theorem existsPerpendicularLattice_of_presentation_circle
    (hCircle : ∀ (height : Q → ℕ) (hQ : IsAcyclicBy height) (e : Q → ℕ)
      (E : CoordRep k Q e), e ≠ 0 → Module.finrank k (homSpace E E) = 1 →
      Subsingleton (extSpace E E) →
      (∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v))) →
      ∀ (T : ∀ v, UniversalProjectiveExtension E v)
        (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
          Subsingleton (extSpace E (T v).total)) (P : PerpendicularBasicPresentation E T),
      ∀ x y, eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0 →
        genericHom x y k = 0 → ∀ M N : ℕ,
        circ k (M • x) (N • y) = circ k (P.simpleDimensionMap hT hQ (M • x))
          (P.simpleDimensionMap hT hQ (N • y))) : ExistsPerpendicularLattice k Q := by
  intro height hQ e E he hEnd hExt
  rcases exceptional_projective_dichotomy E hQ he hEnd hExt with hHom | ⟨v, hv, hP⟩
  · obtain ⟨T, hT, -⟩ := exists_perpendicular_projectives hQ E hEnd hExt hHom
    obtain ⟨P⟩ := exists_perpendicularBasicPresentation E T
    have hC := hCircle height hQ e E he hEnd hExt hHom T hT P
    have hF : Fintype.ofFinite Q = (inferInstance : Fintype Q) := Subsingleton.elim _ _
    have hA : (fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)) =
        (inferInstance : ∀ i j : Q, Fintype (i ⟶ j)) := Subsingleton.elim _ _
    have hCirc (a b : Q → ℕ) := congrArg₂
      (fun (I : Fintype Q) (A : ∀ i j : Q, Fintype (i ⟶ j)) ↦
        @circ Q _ I A k _ a b) hF hA
    have hL := P.latticeData_of_circle hT hQ he hEnd hExt
      (fun x y hEuler hHom M N ↦ (hC x y hEuler hHom M N).trans (hCirc _ _).symm)
    have hType := congrArg₂
      (fun (I : Fintype Q) (A : ∀ i j : Q, Fintype (i ⟶ j)) ↦
        @PerpendicularLatticeData Q I _ A k _ e) hF hA
    exact ⟨hType.mp hL⟩
  · exact ⟨projectivePerpendicularLattice E hQ v hv hP⟩

end Quiver.RepSpace.Reduction
