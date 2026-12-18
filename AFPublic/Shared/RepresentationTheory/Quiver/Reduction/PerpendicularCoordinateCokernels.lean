/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorFreeHomCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveResolution
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSubobjects

/-!
# Actual coordinate cokernels in the perpendicular category

## Main declarations

* `representationCokernelRep`: the actual vertexwise quotient by the image, in coordinates.
* `representationCokernelProjection`: the actual representation morphism to that quotient.
* `representationCokernelProjection_surjective`, `representationCokernelProjection_exact`.
* `representationCokernelRep_perp`: the constructed coordinate cokernel stays perpendicular.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-family paragraph.
No categorical cokernel or essential-surjectivity premise is assumed.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {a b : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b) (f : homSpace A B)

/-- The actual dimensions of the vertexwise image quotient. -/
abbrev representationCokernelDimension (i : Q) : ℕ :=
  Module.finrank k ((Fin (b i) → k) ⧸ (Subrep.range f).carrier i)

/-- The selected finite coordinates on the actual quotient spaces. -/
def representationCokernelCoordinates (i : Q) :
    ((Fin (b i) → k) ⧸ (Subrep.range f).carrier i) ≃ₗ[k]
      (Fin (representationCokernelDimension A B f i) → k) :=
  finiteVertexCoordinates (V := fun i ↦ (Fin (b i) → k) ⧸ (Subrep.range f).carrier i) i

/-- The quotient arrow maps, transported to actual finite coordinate spaces. -/
def representationCokernelRep : CoordRep k Q (representationCokernelDimension A B f) :=
  transport (representationCokernelCoordinates A B f) (Subrep.range f).quotient

/-- The actual vertexwise quotient projection with its commuting-arrow equations. -/
def representationCokernelProjection : homSpace B (representationCokernelRep A B f) :=
  homTargetCoordinateEquiv B (Subrep.range f).quotient
    (representationCokernelCoordinates A B f) (Subrep.projection (Subrep.range f))

/-- The projection is surjective at every vertex, including zero-dimensional ones. -/
theorem representationCokernelProjection_surjective (i : Q) :
    Function.Surjective ((representationCokernelProjection A B f).val i) :=
  (representationCokernelCoordinates A B f i).surjective.comp (Submodule.mkQ_surjective _)

/-- The actual image of the supplied morphism is exactly the kernel of the projection. -/
theorem representationCokernelProjection_exact (i : Q) :
    Function.Exact (f.val i) ((representationCokernelProjection A B f).val i) := by
  intro x
  change (representationCokernelCoordinates A B f i) (((Subrep.range f).carrier i).mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (representationCokernelCoordinates A B f i).injective]
  exact Submodule.Quotient.mk_eq_zero _

/-- Both perpendicular vanishings hold for this actual finite-coordinate quotient. -/
theorem representationCokernelRep_perp [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {e : Q → ℕ} (E : CoordRep k Q e)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B)) :
    Subsingleton (homSpace E (representationCokernelRep A B f)) ∧
      Subsingleton (extSpace E (representationCokernelRep A B f)) := by
  obtain ⟨_, _, hCH, hCE⟩ := perpendicular_kernel_range_quotient E A B f hAH hAE hBH hBE
  exact perpendicular_transport_coordinates E (Subrep.range f).quotient
    (representationCokernelCoordinates A B f) hCH hCE

end Quiver.RepSpace.Reduction
