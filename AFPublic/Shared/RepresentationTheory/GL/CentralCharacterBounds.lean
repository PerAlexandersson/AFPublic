/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.CentralComplementExistence
import Mathlib.Tactic
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom

/-! # Effective central characters force all three polynomial row bounds -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti

open _root_.Matrix YoungDiagram

/-- Positive central multiplicity forces every incident polynomial Weyl module to fit. -/
theorem centralCharacterSpace_row_bounds (n : ℕ) (c : ℤ) (lam mu D : YoungDiagram)
    (hpos : 0 < Module.finrank ℂ (Representation.linearCharacterSpace
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c))) :
    lam.colLen 0 ≤ n ∧ mu.colLen 0 ≤ n ∧ D.colLen 0 ≤ n := by
  have hz (A : YoungDiagram) (hA : ¬ A.colLen 0 ≤ n) :
      Subsingleton (weylModuleOfShape ℂ n A).toSubmodule := by
    rw [Submodule.subsingleton_iff_eq_bot,
      (weylModuleOfShape_eq_bot_iff ℂ n A).mpr (Nat.lt_of_not_ge hA),
      Subrepresentation.toSubmodule_bot]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    by_contra hn
    let _ := hz _ hn
    rw [Module.finrank_zero_of_subsingleton] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- The finite rational Schur--Hom calculation extracts the polynomial complement. -/
theorem exists_complement_of_pos_centralCharacterSpace_unrestricted (n : ℕ) (c : ℤ)
    (lam mu D : YoungDiagram)
    (hpos : 0 < Module.finrank ℂ (Representation.linearCharacterSpace
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c))) :
    ∃ nu : YoungDiagram, ComplementCertificate n (-c) D nu ∧ Nonempty (LRTableau lam nu mu) :=
  exists_complement_of_pos_centralCharacterSpace n c lam mu D
    (centralCharacterSpace_row_bounds n c lam mu D hpos).2.2 hpos

end TauCeti
