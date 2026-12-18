/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.CentralCharacterHom
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import Mathlib.Tactic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import AFPublic.Shared.RepresentationTheory.GL.RationalContragredient
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

/-! # Inserting the empty incoming shape at a leaf -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace TauCeti

open _root_.Matrix

/-- The empty incoming dual is the true tensor unit, for every rank and outgoing shape. -/
theorem nonempty_equiv_weylBotDualTensor (n : ℕ) (D : YoungDiagram) :
    Nonempty (((weylRepOfShape ℂ n ⊥).dual.tprod (weylRepOfShape ℂ n D)).Equiv
      (weylRepOfShape ℂ n D)) := by
  have he : Nonempty ((weylRepOfShape ℂ n ⊥).dual.Equiv (detPowerRep ℂ n 0)) := by
    apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
      (isPolynomialRep_weylRepOfShape n ⊥).isRationalRep.dual
      (isRationalRep_detPowerRep (n := n) 0)
    intro t
    rw [Representation.char_dual, ← map_inv diagGL t,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
      diagramSchurPoly_bot, map_one, char_detPowerRep]
    simp
  obtain ⟨E⟩ := he
  let F : ((detPowerRep ℂ n 0).tprod (weylRepOfShape ℂ n D)).Equiv
      (weylRepOfShape ℂ n D) := by
    rw [detPowerRep_zero]
    exact Representation.TensorProduct.lid ℂ (weylRepOfShape ℂ n D)
  exact ⟨(E.tensorEquiv (Representation.Equiv.refl (weylRepOfShape ℂ n D))).trans F⟩

end TauCeti
