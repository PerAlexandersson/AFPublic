/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.GL.LittlewoodRichardsonHom
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import AFPublic.Shared.RepresentationTheory.GL.WeylHom
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational

/-! # Signed determinant twists and local Schur--Hom dimensions -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix
open scoped TensorProduct

namespace TauCeti

/-- Weyl modules agree with the rational Weyl modules of their row-length weights. -/
theorem nonempty_equiv_weylRepOfShape_rational (n : ℕ) (lam : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) :
    Nonempty ((weylRepOfShape ℂ n lam).Equiv
      (rationalWeylRep ℂ n (weightOfShape n lam))) := by
  apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape n lam).isRationalRep
    (isRationalRep_rationalWeylRep n _)
  intro t
  exact (char_rationalWeylRep_weightOfShape_diagonal ℂ n hlam t).symm

/-- The determinant twist is valid for either sign of the exponent. -/
theorem nonempty_equiv_detPower_tprod_weylRepOfShape (n : ℕ) (lam : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (c : ℤ) :
    Nonempty (((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n lam)).Equiv
      (rationalWeylRep ℂ n ((weightOfShape n lam).shift c))) := by
  let _ : AddCommGroup (ℂ ⊗[ℂ] (weylModuleOfShape ℂ n lam).toSubmodule) :=
    TensorProduct.addCommGroup
  apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_detPowerRep (n := n) c).tprod
      (isPolynomialRep_weylRepOfShape n lam).isRationalRep)
    (isRationalRep_rationalWeylRep n _)
  intro t
  refine (congrFun (Representation.char_tensor
    (detPowerRep ℂ n c) (weylRepOfShape ℂ n lam)) (diagGL t)).trans ?_
  rw [Pi.mul_apply, char_detPowerRep, det_diagGL,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ n hlam]

open Classical in
/-- The local arm multiplicity detects the signed highest-weight equality, with
no positivity condition on the character exponent and no nonzero-rank assumption. -/
theorem finrank_intertwining_detPower_tprod_weylRepOfShape (n : ℕ)
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (c : ℤ) :
    Module.finrank ℂ (((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n lam)).IntertwiningMap
      (weylRepOfShape ℂ n mu)) =
        if ∀ i : Fin n, (lam.rowLen i : ℤ) + c = (mu.rowLen i : ℤ) then 1 else 0 := by
  classical
  obtain ⟨e⟩ := nonempty_equiv_detPower_tprod_weylRepOfShape n lam hlam c
  obtain ⟨f⟩ := nonempty_equiv_weylRepOfShape_rational n mu hmu
  rw [finrank_intertwining_congr_left (weylRepOfShape ℂ n mu) e,
    finrank_intertwining_congr_right _ f, finrank_intertwining_rationalWeylRep]
  congr 1
  apply propext
  constructor
  · intro h i
    have hi := congrArg (fun l : DominantWeight n ↦ l.val i) h
    simpa only [DominantWeight.shift_apply, weightOfShape_apply] using hi
  · intro h
    apply Subtype.ext
    funext i
    exact h i

end TauCeti
