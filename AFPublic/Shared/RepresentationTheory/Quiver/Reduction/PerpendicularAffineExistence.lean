/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineCircle
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularExistenceAssembly
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularLatticeAssembly
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen

/-! # Unconditional perpendicular lattice existence in characteristic zero -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- The actual presentation now supplies every lattice field without a circle provider. -/
def PerpendicularBasicPresentation.latticeData {e : Q → ℕ} {E : CoordRep k Q e}
    {T : ∀ v, UniversalProjectiveExtension E v} (P : PerpendicularBasicPresentation E T)
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total))
    {height : Q → ℕ} (hQ : IsAcyclicBy height) (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E)) :
    PerpendicularLatticeData k e :=
  P.latticeData_of_circle hT hQ he hEnd hExt
    (fun x y hxy _ M N ↦ P.simpleDimensionMap_circ_scaled hT hQ x y hxy M N)

/-- All exceptional objects have the required lattice, including the projective branch. -/
theorem existsPerpendicularLattice_charZero [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] :
    ExistsPerpendicularLattice k Q := by
  apply existsPerpendicularLattice_of_presentation_circle
  intro height hQ e E _ _ _ _ T hT P x y hxy _ M N
  have hF : Fintype.ofFinite Q = (inferInstance : Fintype Q) := Subsingleton.elim _ _
  have hA : (fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)) =
      (inferInstance : ∀ i j : Q, Fintype (i ⟶ j)) := Subsingleton.elim _ _
  have hCirc (a b : Q → ℕ) := congrArg₂
    (fun (I : Fintype Q) (A : ∀ i j : Q, Fintype (i ⟶ j)) ↦
      @circ Q _ I A k _ a b) hF hA
  exact (P.simpleDimensionMap_circ_scaled hT hQ x y hxy M N).trans (hCirc _ _)

end Quiver.RepSpace.Reduction
