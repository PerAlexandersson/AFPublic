/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.WeylContragredient
import AFPublic.Shared.RepresentationTheory.GL.DeterminantHom
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import Mathlib.Tactic
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import AFPublic.Shared.RepresentationTheory.GL.LittlewoodRichardsonHom
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import AFPublic.Shared.RepresentationTheory.GL.RationalContragredient
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

/-! # Complemented dual Weyl modules and the central LR Hom dimension -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix
open scoped TensorProduct

namespace TauCeti

/-- The actual dual polynomial Weyl module has negated reverse highest weight. -/
theorem nonempty_equiv_weylRepOfShape_dual_rational (n : ℕ) (D : YoungDiagram)
    (hD : D.colLen 0 ≤ n) :
    Nonempty ((weylRepOfShape ℂ n D).dual.Equiv
      (rationalWeylRep ℂ n (weightOfShape n D).dual)) := by
  obtain ⟨E⟩ := nonempty_equiv_weylRepOfShape_rational n D hD
  obtain ⟨F⟩ := nonempty_equiv_rationalWeylRep_dual (weightOfShape n D)
  have he : Nonempty ((weylRepOfShape ℂ n D).dual.Equiv
      (rationalWeylRep ℂ n (weightOfShape n D)).dual) := by
    apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
      (isPolynomialRep_weylRepOfShape n D).isRationalRep.dual
      (isRationalRep_rationalWeylRep n _).dual
    intro t
    rw [Representation.char_dual, Representation.char_dual]
    exact congrFun (Representation.char_iso E) (diagGL t)⁻¹
  exact ⟨he.some.trans F⟩

/-- Twisting an arbitrary rational Weyl module adds the signed determinant exponent. -/
theorem nonempty_equiv_detPower_tprod_rationalWeylRep (n : ℕ) (l : DominantWeight n)
    (c : ℤ) : Nonempty (((detPowerRep ℂ n c).tprod (rationalWeylRep ℂ n l)).Equiv
      (rationalWeylRep ℂ n (l.shift c))) := by
  let _ : AddCommGroup (ℂ ⊗[ℂ] (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :=
    TensorProduct.addCommGroup
  apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_detPowerRep (n := n) c).tprod (isRationalRep_rationalWeylRep n l))
    (isRationalRep_rationalWeylRep n _)
  intro t
  rw [Representation.char_tensor, Pi.mul_apply, char_detPowerRep, det_diagGL,
    char_rationalWeylRep_shift_diagonal]

/-- The determinant-twisted dual has its shifted rational highest weight before any
polynomiality or complement is known. -/
theorem nonempty_equiv_detPower_tprod_dual_rational (n : ℕ) (D : YoungDiagram)
    (hD : D.colLen 0 ≤ n) (c : ℤ) :
    Nonempty (((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n D).dual).Equiv
      (rationalWeylRep ℂ n ((weightOfShape n D).dual.shift c))) := by
  obtain ⟨E⟩ := nonempty_equiv_weylRepOfShape_dual_rational n D hD
  obtain ⟨F⟩ := nonempty_equiv_detPower_tprod_rationalWeylRep n (weightOfShape n D).dual c
  let T := (Representation.Equiv.refl (detPowerRep ℂ n c)).externalTensor E
  let T' : ((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n D).dual).Equiv
      ((detPowerRep ℂ n c).tprod (rationalWeylRep ℂ n (weightOfShape n D).dual)) :=
    .mk T.toLinearEquiv (fun g ↦ by
      simpa only [Representation.externalTensor_apply, Representation.tprod_apply] using
        T.isIntertwining' (g, g))
  exact ⟨T'.trans F⟩

/-- A complement is precisely equality with the shifted dual highest weight. -/
theorem complementCertificate_weight_eq {n : ℕ} {c : ℤ} {D nu : YoungDiagram}
    (C : YoungDiagram.ComplementCertificate n c D nu) :
    (weightOfShape n D).dual.shift c = weightOfShape n nu := by
  apply Subtype.ext
  funext i
  simp only [DominantWeight.shift_apply, DominantWeight.dual_apply, weightOfShape_apply]
  have hi := C.row_eq i.val i.isLt
  have hr : i.rev.val = n - 1 - i.val := by rw [Fin.val_rev]; lia
  rw [hr]
  lia

/-- The signed central complement yields an equivariant polynomial module, without a
nonzero-rank or positivity assumption on the determinant exponent. -/
theorem nonempty_equiv_detPower_tprod_dual_of_complement {n : ℕ} {c : ℤ}
    {D nu : YoungDiagram} (C : YoungDiagram.ComplementCertificate n c D nu) :
    Nonempty (((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n D).dual).Equiv
      (weylRepOfShape ℂ n nu)) := by
  obtain ⟨E⟩ := nonempty_equiv_weylRepOfShape_dual_rational n D C.left_bound
  obtain ⟨F⟩ := nonempty_equiv_detPower_tprod_rationalWeylRep n (weightOfShape n D).dual c
  obtain ⟨H⟩ := nonempty_equiv_weylRepOfShape_rational n nu C.right_bound
  let T := (Representation.Equiv.refl (detPowerRep ℂ n c)).externalTensor E
  let T' : ((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n D).dual).Equiv
      ((detPowerRep ℂ n c).tprod (rationalWeylRep ℂ n (weightOfShape n D).dual)) :=
    .mk T.toLinearEquiv (fun g ↦ by
      simpa only [Representation.externalTensor_apply, Representation.tprod_apply] using
        T.isIntertwining' (g, g))
  have he := complementCertificate_weight_eq C
  rw [he] at F
  exact ⟨(T'.trans F).trans H.symm⟩

/-- The central Schur--Hom dimension with the actual determinant-twisted dual module. -/
theorem finrank_intertwining_central_complement {n : ℕ} {c : ℤ}
    {D nu : YoungDiagram} (C : YoungDiagram.ComplementCertificate n c D nu)
    (lam mu : YoungDiagram) :
    Module.finrank ℂ (((detPowerRep ℂ n c).tprod (weylRepOfShape ℂ n D).dual).IntertwiningMap
      ((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu))) =
        Nat.card (LRTableau lam nu mu) := by
  obtain ⟨E⟩ := nonempty_equiv_detPower_tprod_dual_of_complement C
  rw [finrank_intertwining_congr_left _ E]
  exact finrank_intertwining_tprod_weylRepOfShape n lam mu nu C.right_bound

end TauCeti
