/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.ComplementHom
public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom
import Mathlib.Tactic
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import AFPublic.Shared.RepresentationTheory.GL.LittlewoodRichardsonHom
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import AFPublic.Shared.RepresentationTheory.GL.RationalContragredient
public import AFPublic.Shared.RepresentationTheory.GL.MatrixPolynomialCauchy
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

/-! # The actual three-dual central character space counts LR tableaux -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace Representation

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Evaluation is equivariant for the original action and its contragredient bidual. -/
def doubleDualEquiv [Module.Finite k V] (ρ : Representation k G V) : ρ.Equiv ρ.dual.dual :=
  .mk (Module.evalEquiv k V) fun g ↦ by
    ext v f
    simp only [LinearMap.comp_apply, dual_apply,
      Module.Dual.transpose_apply, inv_inv]
    rfl

/-- Pulling both a representation and its character back through an automorphism preserves
its actual character submodule on the same carrier. -/
theorem linearCharacterSpace_compEquiv (ρ : Representation k G V) (e : G ≃* G)
    (χ : G →* kˣ) :
    linearCharacterSpace (ρ.comp e.toMonoidHom) (χ.comp e.toMonoidHom) =
      linearCharacterSpace ρ χ := by
  ext v
  constructor
  · intro h g
    obtain ⟨g, rfl⟩ := e.surjective g
    exact h g
  · intro h g
    exact h (e g)

/-- Tensoring two representation equivalences is equivariant. -/
def Equiv.tensorEquiv {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] {ρ : Representation k G V} {ρ' : Representation k G V'}
    {σ : Representation k G W} {σ' : Representation k G W'}
    (E : ρ.Equiv ρ') (F : σ.Equiv σ') : (ρ.tprod σ).Equiv (ρ'.tprod σ') :=
  .mk (TensorProduct.congr E.toLinearEquiv F.toLinearEquiv) fun g ↦
    (E.toIntertwiningMap.tensor F.toIntertwiningMap).isIntertwining' g

end Representation

namespace TauCeti

open _root_.Matrix

/-- Inverse transpose inverts the determinant character, including rank zero. -/
theorem det_inverseTransposeGL (n : ℕ) (g : GL (Fin n) ℂ) :
    GeneralLinearGroup.det (inverseTransposeGL n g) = (GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (inverseTransposeGL n g : Matrix (Fin n) (Fin n) ℂ).det = _
  rw [coe_inverseTransposeGL, det_transpose]
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) (map_inv GeneralLinearGroup.det g)

/-- The three true dual factors agree equivariantly with inverse-transpose restriction
of their original tensor representation. -/
theorem nonempty_equiv_threeDual_inverseTranspose (n : ℕ) (lam mu D : YoungDiagram) :
    Nonempty (Representation.Equiv
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu)).tprod
        (weylRepOfShape ℂ n D)).comp (inverseTransposeGL n).toMonoidHom)) := by
  have hl := (isPolynomialRep_weylRepOfShape n lam).isRationalRep
  have hm := (isPolynomialRep_weylRepOfShape n mu).isRationalRep
  have hD := (isPolynomialRep_weylRepOfShape n D).isRationalRep
  have hcov : IsRationalRep (((weylRepOfShape ℂ n lam).tprod
      (weylRepOfShape ℂ n mu)).tprod (weylRepOfShape ℂ n D)) := (hl.tprod hm).tprod hD
  apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := (Module.Dual ℂ (weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
      Module.Dual ℂ (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ]
      Module.Dual ℂ (weylModuleOfShape ℂ n D).toSubmodule)
    (W' := ((weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ] (weylModuleOfShape ℂ n D).toSubmodule)
    (σ := (((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu)).tprod
      (weylRepOfShape ℂ n D)).comp (inverseTransposeGL n).toMonoidHom)
    ((hl.dual.tprod hm.dual).tprod hD.dual)
    (IsRationalRep.comp_inverseTransposeGL (n := n)
      (V := ((weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ] (weylModuleOfShape ℂ n D).toSubmodule)
      hcov)
  intro t
  change _ = Representation.character (k := ℂ)
    (V := ((weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ] (weylModuleOfShape ℂ n D).toSubmodule)
    (((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu)).tprod
      (weylRepOfShape ℂ n D)) (inverseTransposeGL n (diagGL t))
  rw [inverseTransposeGL_diagGL]
  simp only [Representation.char_tensor, Pi.mul_apply, Representation.char_dual]

/-- The actual central character multiplicity is the dimension of its signed
complemented-source Hom space, before a polynomial complement is known to exist. -/
theorem finrank_centralCharacterSpace_eq_intertwining (n : ℕ) (c : ℤ)
    (lam mu D : YoungDiagram) :
    Module.finrank ℂ (Representation.linearCharacterSpace
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c)) =
        Module.finrank ℂ (((detPowerRep ℂ n (-c)).tprod
          (weylRepOfShape ℂ n D).dual).IntertwiningMap
          ((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu))) := by
  let ρ := (weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu)
  let σ := weylRepOfShape ℂ n D
  let χ : GL (Fin n) ℂ →* ℂˣ := GeneralLinearGroup.det ^ (-c)
  have hc : χ.comp (inverseTransposeGL n).toMonoidHom = GeneralLinearGroup.det ^ c := by
    apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det ((inverseTransposeGL n) g) ^ (-c) =
      GeneralLinearGroup.det g ^ c
    rw [det_inverseTransposeGL, _root_.inv_zpow, _root_.zpow_neg, inv_inv]
  obtain ⟨E⟩ := nonempty_equiv_threeDual_inverseTranspose n lam mu D
  have hE := (Representation.Equiv.linearCharacterSpaceEquiv
    (V := (Module.Dual ℂ (weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
      Module.Dual ℂ (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ]
      Module.Dual ℂ (weylModuleOfShape ℂ n D).toSubmodule)
    (W := ((weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n mu).toSubmodule) ⊗[ℂ] (weylModuleOfShape ℂ n D).toSubmodule)
    (σ := (ρ.tprod σ).comp (inverseTransposeGL n).toMonoidHom) E
    (GeneralLinearGroup.det ^ c)).finrank_eq
  rw [hE, ← hc, Representation.linearCharacterSpace_compEquiv]
  let F := (Representation.TensorProduct.comm ρ σ).trans
    ((Representation.doubleDualEquiv σ).tensorEquiv (Representation.Equiv.refl ρ))
  rw [(F.linearCharacterSpaceEquiv χ).finrank_eq,
    (Representation.dualTensorCharacterEquiv σ.dual ρ χ).finrank_eq]
  have H := Representation.tprodEquivCharTwist χ σ.dual
  rw [← finrank_intertwining_congr_left ρ H, ← detPowerRep_def ℂ n (-c)]

/-- The central GL character subspace of the three actual dual Weyl factors has the
ordinary LR multiplicity after the signed complement. -/
theorem finrank_centralCharacterSpace {n : ℕ} {c : ℤ} {D nu : YoungDiagram}
    (C : YoungDiagram.ComplementCertificate n (-c) D nu) (lam mu : YoungDiagram) :
    Module.finrank ℂ (Representation.linearCharacterSpace
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c)) =
        Nat.card (LRTableau lam nu mu) := by
  rw [finrank_centralCharacterSpace_eq_intertwining]
  exact finrank_intertwining_central_complement C lam mu

end TauCeti
