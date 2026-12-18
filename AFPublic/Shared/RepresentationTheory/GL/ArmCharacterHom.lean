/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

import AFPublic.Shared.RepresentationTheory.GL.DeterminantHom
public import TauCeti.RepresentationTheory.Invariants
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.GL.LittlewoodRichardsonHom
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.Character.Twist

/-! # The local arm tensor character space is a Schur--Hom space -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace Representation

variable {k G V W Z : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z]

/-- Vectors transforming by the specified one-dimensional character. -/
def linearCharacterSpace (ρ : Representation k G V) (χ : G →* kˣ) : Submodule k V where
  carrier := {v | ∀ g, ρ g v = (χ g : k) • v}
  zero_mem' := by simp
  add_mem' hv hw g := by simp only [map_add, hv g, hw g, smul_add]
  smul_mem' c v hv g := by simp only [map_smul, hv g, smul_comm c]

/-- An equivariant isomorphism restricts to each character subspace. -/
def Equiv.linearCharacterSpaceEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (χ : G →* kˣ) : linearCharacterSpace ρ χ ≃ₗ[k] linearCharacterSpace σ χ where
  toFun v := ⟨e v, fun g ↦ by
    exact (LinearMap.congr_fun (e.isIntertwining' g) v.val).symm.trans
      ((congrArg e.toLinearEquiv (v.property g)).trans (map_smul e _ _))⟩
  invFun v := ⟨e.symm v, fun g ↦ by
    exact (LinearMap.congr_fun (e.symm.isIntertwining' g) v.val).symm.trans
      ((congrArg e.symm.toLinearEquiv (v.property g)).trans (map_smul e.symm _ _))⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv v := Subtype.ext (e.symm_apply_apply v)
  right_inv v := Subtype.ext (e.apply_symm_apply v)

/-- The eigencharacter condition on a linear-Hom representation is precisely the
intertwining condition after twisting the source by that character. -/
def linHomCharacterEquiv (ρ : Representation k G V) (σ : Representation k G W)
    (χ : G →* kˣ) :
    linearCharacterSpace (linHom ρ σ) χ ≃ₗ[k] (charTwist χ ρ).IntertwiningMap σ where
  toFun f := ⟨f.val, fun g ↦ by
    ext v
    have hf := LinearMap.congr_fun (f.property g) (ρ g v)
    simpa only [linHom_apply, LinearMap.comp_apply, inv_self_apply,
      LinearMap.smul_apply, charTwist_apply_apply, map_smul] using hf.symm⟩
  invFun f := ⟨f.toLinearMap, fun g ↦ by
    ext v
    have hf := LinearMap.congr_fun (f.isIntertwining' g) (ρ g⁻¹ v)
    simpa only [linHom_apply, LinearMap.comp_apply, self_inv_apply,
      LinearMap.smul_apply, charTwist_apply_apply, map_smul] using hf.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual local dual tensor character subspace is the shifted-source Hom space. -/
def dualTensorCharacterEquiv [Module.Finite k V] (ρ : Representation k G V)
    (σ : Representation k G W) (χ : G →* kˣ) :
    linearCharacterSpace (ρ.dual.tprod σ) χ ≃ₗ[k]
      (charTwist χ ρ).IntertwiningMap σ :=
  ((Equiv.dualTensorHom ρ σ).linearCharacterSpaceEquiv χ).trans (linHomCharacterEquiv ρ σ χ)

end Representation

namespace TauCeti

open _root_.Matrix

open Classical in
/-- Local arm multiplicities, on the dual-tensor character space itself. -/
theorem finrank_armCharacterSpace (n : ℕ) (lam mu : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (c : ℤ) :
    Module.finrank ℂ (Representation.linearCharacterSpace
      ((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu))
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c)) =
        if ∀ i : Fin n, (lam.rowLen i : ℤ) + c = (mu.rowLen i : ℤ) then 1 else 0 := by
  classical
  rw [(Representation.dualTensorCharacterEquiv _ _ _).finrank_eq]
  have he := Representation.tprodEquivCharTwist
    ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c) (weylRepOfShape ℂ n lam)
  rw [← finrank_intertwining_congr_left (weylRepOfShape ℂ n mu) he]
  rw [← detPowerRep_def ℂ n c]
  exact finrank_intertwining_detPower_tprod_weylRepOfShape n lam mu hlam hmu c

open Classical in
/-- The arm formula including vanishing at every invalid endpoint row bound. -/
theorem finrank_armCharacterSpace_unrestricted (n : ℕ) (lam mu : YoungDiagram) (c : ℤ) :
    Module.finrank ℂ (Representation.linearCharacterSpace
      ((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu))
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c)) =
        if lam.colLen 0 ≤ n ∧ mu.colLen 0 ≤ n ∧
          ∀ i : Fin n, (lam.rowLen i : ℤ) + c = (mu.rowLen i : ℤ) then 1 else 0 := by
  classical
  by_cases hl : lam.colLen 0 ≤ n
  · by_cases hm : mu.colLen 0 ≤ n
    · simpa only [hl, hm, true_and] using finrank_armCharacterSpace n lam mu hl hm c
    · have : Subsingleton (weylModuleOfShape ℂ n mu).toSubmodule := by
        rw [Submodule.subsingleton_iff_eq_bot,
          (weylModuleOfShape_eq_bot_iff ℂ n mu).mpr (Nat.lt_of_not_ge hm),
          Subrepresentation.toSubmodule_bot]
      rw [Module.finrank_zero_of_subsingleton]
      simp only [hm, false_and, and_false, ite_false]
  · have : Subsingleton (weylModuleOfShape ℂ n lam).toSubmodule := by
      rw [Submodule.subsingleton_iff_eq_bot,
        (weylModuleOfShape_eq_bot_iff ℂ n lam).mpr (Nat.lt_of_not_ge hl),
        Subrepresentation.toSubmodule_bot]
    rw [Module.finrank_zero_of_subsingleton]
    simp only [hl, false_and, ite_false]

end TauCeti
