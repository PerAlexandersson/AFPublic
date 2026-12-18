/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DeletedVertexDimensions
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.IntegralPathBasis
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection

/-!
# The full perpendicular lattice in the projective branch

## Main declarations

* `generic_perp_iff_zero_of_projective_dimension`: the exact nonnegative cone.
* `projectivePerpendicularLattice`: all lattice fields, including circle comparison.

Source: companion revision 6b849680, `models-proposition-1`, support-zero and perpendicular
paragraphs; DW Theorems 2.28 and 2.39. The actual quiver is obtained by deleting the projective
vertex. All complete semi-invariant comparisons are the proved polynomial renaming theorem.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e)
variable {height : Q → ℕ} (hQ : IsAcyclicBy height) (v : Q)
variable (he : e = fun j ↦ Nat.card (Path v j))
variable (hP : ∀ (d : Q → ℕ) (B : CoordRep k Q d), Subsingleton (extSpace E B))

include hQ he hP

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A projective source with the vertex-projective dimension has precisely the zero-vertex
perpendicular cone. The generic Ext minimum is witnessed by the actual source E. -/
theorem generic_perp_iff_zero_of_projective_dimension
    [∀ i j : Q, Finite (i ⟶ j)] (d : Q → ℕ) :
    (genericHom e d k = 0 ∧ genericExt e d k = 0) ↔ d v = 0 := by
  classical
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  let _ (i j : Q) : Finite (Path i j) := finite_paths_of_height hQ i j
  have hExt : genericExt e d k = 0 := by
    let B : CoordRep k Q d := 0
    let := hP d B
    exact Nat.eq_zero_of_le_zero ((genericExt_le E B).trans_eq
      Module.finrank_zero_of_subsingleton)
  have hEuler := genericHom_sub_genericExt e d k
  have heZ : (fun i ↦ (e i : ℤ)) = pathDimensionZ Q v := by rw [he]; rfl
  rw [hExt, Nat.cast_zero, sub_zero, heZ, eulerForm_pathDimensionZ_left] at hEuler
  have hHom : genericHom e d k = d v := by exact_mod_cast hEuler
  simp only [hHom, hExt, and_true]

include hQ he hP in
/-- Literal vertex deletion supplies EVERY field of the projective perpendicular lattice.
In particular no circle-comparison or family-comparison premise is present. -/
def projectivePerpendicularLattice : PerpendicularLatticeData k e := by
  classical
  let _ (i j : Q) : Finite (Path i j) := finite_paths_of_height hQ i j
  let D := zeroExtendDimension v ℕ
  let DZ := zeroExtendDimension v ℤ
  have heZ : (fun i ↦ (e i : ℤ)) = pathDimensionZ Q v := by rw [he]; rfl
  exact {
    reduced := {
      Vertex := DeletedVertex v
      quiver := deletedVertexQuiver v
      vertices := inferInstance
      arrows := fun _ _ ↦ inferInstance
      height := fun i ↦ height i.val
      increasing := fun i j h ↦ hQ i.val j.val h }
    vertex_drop := deleteVertex_card v
    dimMap := D
    dimMapZ := DZ
    map_nat := fun d ↦ by
      ext i
      by_cases hi : i = v <;> simp [DZ, D, zeroExtendDimension, hi]
    injective := zeroExtendDimension_injective v ℤ
    euler_isometry := fun x y ↦ by
      simpa only [DZ, zeroExtendDimension_subtype] using
        eulerForm_deleteVertex v (DZ x) (DZ y)
          (zeroExtendDimension_at v ℤ x) (zeroExtendDimension_at v ℤ y)
    image_iff_euler_zero := fun y ↦ by
      rw [zeroExtendDimension_range, heZ, eulerForm_pathDimensionZ_left]
    image_nat_iff_perp := fun d ↦ by
      rw [zeroExtendDimension_range]
      exact (generic_perp_iff_zero_of_projective_dimension E hQ v he hP d).symm
    genericHom_map := fun x y ↦ by
      simpa only [zeroExtendDimension_subtype] using genericHom_deleteVertex v
        (zeroExtendDimension_at v ℕ x) (zeroExtendDimension_at v ℕ y)
    circ_map := fun x y _ _ M N ↦ by
      simpa only [zeroExtendDimension_subtype] using circ_deleteVertex (k := k) v
        (zeroExtendDimension_at v ℕ (M • x)) (zeroExtendDimension_at v ℕ (N • y)) }

end Quiver.RepSpace.Reduction
