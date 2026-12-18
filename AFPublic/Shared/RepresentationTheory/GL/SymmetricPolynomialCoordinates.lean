/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import Mathlib.Tactic

/-!
# Symmetric tensors and actual homogeneous polynomial substitutions

## Main declarations

* `TauCeti.symmetricPolynomialEquiv`: the basis-coordinate equivalence in any finite dimension.
* `TauCeti.symmetricPolynomialEquiv_map`: it intertwines linear maps and actual substitutions.
* `TauCeti.homogeneousPolynomialRep`: the homogeneous action in basis coordinates.
* `TauCeti.coe_homogeneousPolynomialRep_apply`: its action is the stated polynomial substitution.

Source: companion `prelim-the-three-arm-calculation`, revision `6b849680`, matrix
coordinate adapter. The underlying symmetric-algebra equivalences come from pinned
Tau Ceti `d91980bd`, `SymmetricAlgebra/BasisComparison` and `SymmetricPower/Algebra`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial
open scoped TensorProduct

namespace TauCeti

variable {k : Type} {ι V G : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Monoid G]

/-- Multiplying symmetric tensors in basis coordinates gives homogeneous polynomials. -/
def symmetricPolynomialEquiv (b : Module.Basis ι k V) (d : ℕ) :
    Sym[k]^d V ≃ₗ[k] homogeneousSubmodule ι k d :=
  (SymmetricPower.equivHomogeneous d).trans
    (SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial k V b d)

/-- The basis-coordinate substitution induced by a linear endomorphism. -/
def basisPolynomialSubstitution (b : Module.Basis ι k V) (f : V →ₗ[k] V) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i ↦ b.constr k X (f (b i))

/-- The symmetric tensor is sent to the product of the linear forms of its factors. -/
theorem coe_symmetricPolynomialEquiv_tprod (b : Module.Basis ι k V) (d : ℕ)
    (v : Fin d → V) :
    (symmetricPolynomialEquiv b d (⨂ₛ[k] i, v i) : MvPolynomial ι k) =
      ∏ i, b.constr k X (v i) := by
  simp only [symmetricPolynomialEquiv, LinearEquiv.trans_apply,
    SymmetricAlgebra.coe_homogeneousSubmoduleEquivMvPolynomial_apply,
    SymmetricPower.coe_equivHomogeneous_apply, SymmetricPower.toSymmetricAlgebra_tprod,
    map_prod, _root_.SymmetricAlgebra.equivMvPolynomial_ι]

/-- Substitution acts on a linear form by the original linear endomorphism. -/
theorem basisPolynomialSubstitution_linearForm (b : Module.Basis ι k V)
    (f : V →ₗ[k] V) (v : V) :
    basisPolynomialSubstitution b f (b.constr k X v) = b.constr k X (f v) := by
  have he : (basisPolynomialSubstitution b f).toLinearMap.comp (b.constr k X) =
      (b.constr k X).comp f := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, AlgHom.toLinearMap_apply,
      basisPolynomialSubstitution, aeval_X]
  exact LinearMap.congr_fun he v

/-- The symmetric-power coordinate equivalence intertwines arbitrary linear substitutions. -/
theorem symmetricPolynomialEquiv_map (b : Module.Basis ι k V) (d : ℕ)
    (f : V →ₗ[k] V) (x : Sym[k]^d V) :
    (symmetricPolynomialEquiv b d (SymmetricPower.map (ι := Fin d) f x) : MvPolynomial ι k) =
      basisPolynomialSubstitution b f (symmetricPolynomialEquiv b d x) := by
  have he : (homogeneousSubmodule ι k d).subtype.comp
      ((symmetricPolynomialEquiv b d).toLinearMap.comp (SymmetricPower.map (ι := Fin d) f)) =
      (basisPolynomialSubstitution b f).toLinearMap.comp
        ((homogeneousSubmodule ι k d).subtype.comp (symmetricPolynomialEquiv b d).toLinearMap) := by
    apply SymmetricPower.ext
    intro v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      SymmetricPower.map_tprod, coe_symmetricPolynomialEquiv_tprod,
      AlgHom.toLinearMap_apply, map_prod, basisPolynomialSubstitution_linearForm]
  exact LinearMap.congr_fun he x

/-- The homogeneous polynomial representation in the actual basis-coordinate space. -/
def homogeneousPolynomialRep (b : Module.Basis ι k V) (ρ : _root_.Representation k G V)
    (d : ℕ) : _root_.Representation k G (homogeneousSubmodule ι k d) :=
  (symmetricPolynomialEquiv b d).conjRingEquiv.toMonoidHom.comp (ρ.symmetricPower d)

/-- The coordinate dictionary is equivariant. -/
def symmetricPolynomialRepEquiv (b : Module.Basis ι k V) (ρ : _root_.Representation k G V)
    (d : ℕ) : (ρ.symmetricPower d).Equiv (homogeneousPolynomialRep b ρ d) :=
  .mk (symmetricPolynomialEquiv b d) fun g ↦ by
    ext x
    simp [homogeneousPolynomialRep, LinearEquiv.conjRingEquiv]

/-- The transported representation is exactly the actual substitution on polynomials. -/
theorem coe_homogeneousPolynomialRep_apply (b : Module.Basis ι k V)
    (ρ : _root_.Representation k G V) (d : ℕ) (g : G) (p : homogeneousSubmodule ι k d) :
    (homogeneousPolynomialRep b ρ d g p : MvPolynomial ι k) =
      basisPolynomialSubstitution b (ρ g) p := by
  change (symmetricPolynomialEquiv b d
    (ρ.symmetricPower d g ((symmetricPolynomialEquiv b d).symm p)) : MvPolynomial ι k) = _
  rw [Representation.symmetricPower_apply, symmetricPolynomialEquiv_map,
    LinearEquiv.apply_symm_apply]

end TauCeti
