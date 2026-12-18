/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularBasicPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalProjectiveDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectivePerpendicularLattice
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveConstruction

/-! # Actual basic presentations for omitted exceptional objects -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

namespace ExceptionalDivisorWitness

variable {b : Q → ℕ} {O : Set (CoordRep k Q b)} {f : MvPolynomial (RepVar b) k}

theorem exists_basic_presentation (W : ExceptionalDivisorWitness b O f)
    {height : Q → ℕ} (hQ : IsAcyclicBy height) (hb : ∀ v, 0 < b v)
    (hO : O.Nonempty) :
    ∃ T : ∀ v, UniversalProjectiveExtension W.E v,
      (∀ v, Subsingleton (homSpace W.E (T v).total) ∧
        Subsingleton (extSpace W.E (T v).total)) ∧
      Nonempty (PerpendicularBasicPresentation W.E T) := by
  rcases exceptional_projective_dichotomy W.E hQ W.nonzero W.hom_self W.ext_self with
    hHom | ⟨v, hv, hP⟩
  · obtain ⟨T, hT, _⟩ :=
      exists_perpendicular_projectives hQ W.E W.hom_self W.ext_self hHom
    exact ⟨T, hT, exists_perpendicularBasicPresentation W.E T⟩
  · obtain ⟨B, hB⟩ := hO
    let _ := (W.perp_open B hB).1
    let _ := (W.perp_open B hB).2
    have hH : genericHom W.e b k = 0 := Nat.eq_zero_of_le_zero
      ((genericHom_le W.E B).trans_eq Module.finrank_zero_of_subsingleton)
    have hE : genericExt W.e b k = 0 := Nat.eq_zero_of_le_zero
      ((genericExt_le W.E B).trans_eq Module.finrank_zero_of_subsingleton)
    have hz := (generic_perp_iff_zero_of_projective_dimension W.E hQ v hv hP b).mp ⟨hH, hE⟩
    exact ((Nat.ne_of_gt (hb v)) hz).elim

end ExceptionalDivisorWitness
end Quiver.RepSpace.Reduction
