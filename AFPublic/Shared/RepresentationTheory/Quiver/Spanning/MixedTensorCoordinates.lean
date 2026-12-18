/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorFFT
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearTensor

/-!
# The frozen mixed polynomial coordinates and their tensor action

## Main declarations

* `mixedTensorPolynomialEquiv`: the actual multilinear submodule.
* `mixedTensorPolynomialEquiv_expansion`: literal coordinate coefficients.
* `mixedPullback_eq_mixedLinearPullback`: the frozen SL inverse convention.
* `mixedTensorPolynomialEquiv_sl`: transport of that actual action.

Vector coefficient slots carry the transpose parameter; covector coefficient
slots carry the inverse parameter. The sigma/product variable renaming and
homogeneous-submodule transport are explicit.

Worksheet A3 in issue144-7594089647.md and issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] (n p q : ℕ)

/-- The dependent and product presentations of the actual mixed coordinate variables. -/
def mixedSigmaEquiv : (Σ _ : Fin p ⊕ Fin q, Fin n) ≃ MixedVar n p q where
  toFun x := (x.1, x.2)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Renaming the sigma coordinates identifies the two actual multilinear submodules. -/
def mixedSigmaPolynomialEquiv :
    weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun _ : Fin p ⊕ Fin q ↦ Fin n))
        (squarefreeExponent (Fin p ⊕ Fin q)) ≃ₗ[k]
      weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
        (squarefreeExponent (Fin p ⊕ Fin q)) where
  toFun f := ⟨rename (mixedSigmaEquiv n p q) f, by
    rw [rename_eq_aeval]
    exact f.property.aeval fun i ↦ isWeightedHomogeneous_X k _ _⟩
  invFun f := ⟨rename (mixedSigmaEquiv n p q).symm f, by
    rw [rename_eq_aeval]
    exact f.property.aeval fun i ↦ isWeightedHomogeneous_X k _ _⟩
  left_inv f := Subtype.ext (by simp only [rename_rename, Equiv.symm_comp_self, rename_id_apply])
  right_inv f := Subtype.ext (by simp only [rename_rename, Equiv.self_comp_symm, rename_id_apply])
  map_add' f g := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c f := by apply Subtype.ext; exact map_smul _ _ _

/-- Mixed coordinate tensors and the frozen multilinear polynomial submodule. -/
def mixedTensorPolynomialEquiv : (⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) ≃ₗ[k]
    weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
      (squarefreeExponent (Fin p ⊕ Fin q)) :=
  (multilinearTensorEquiv (k := k)).trans (mixedSigmaPolynomialEquiv k n p q)

/-- The actual mixed polynomial of a coordinate basis tensor is its coordinate monomial. -/
theorem mixedTensorPolynomialEquiv_basis (a : Fin p ⊕ Fin q → Fin n) :
    (mixedTensorPolynomialEquiv k n p q (PiTensorProduct.tprod k
        (fun i ↦ Pi.basisFun k (Fin n) (a i))) : MvPolynomial (MixedVar n p q) k) =
      ∏ i : Fin p ⊕ Fin q, X (i, a i) := by
  change rename (mixedSigmaEquiv n p q)
    (multilinearTensorEquiv (k := k) (J := fun _ ↦ Fin n)
      (PiTensorProduct.tprod k (fun i ↦ Pi.basisFun k (Fin n) (a i))) :
        MvPolynomial (Σ _ : Fin p ⊕ Fin q, Fin n) k) = _
  rw [multilinearTensorEquiv_basis, monomial_assignmentExponent, map_prod]
  simp only [rename_X, mixedSigmaEquiv, Equiv.coe_fn_mk]

/-- A pure mixed tensor maps to the product of its actual linear coordinate forms. -/
theorem mixedTensorPolynomialEquiv_tprod (v : Fin p ⊕ Fin q → Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q (PiTensorProduct.tprod k v) :
        MvPolynomial (MixedVar n p q) k) =
      ∏ i : Fin p ⊕ Fin q, ∑ r : Fin n, C (v i r) * X (i, r) := by
  change rename (mixedSigmaEquiv n p q)
    (multilinearTensorEquiv (k := k) (J := fun _ ↦ Fin n) (PiTensorProduct.tprod k v) :
      MvPolynomial (Σ _ : Fin p ⊕ Fin q, Fin n) k) = _
  rw [multilinearTensorEquiv_tprod, map_prod]
  simp only [map_sum, map_mul, rename_C, rename_X, mixedSigmaEquiv, Equiv.coe_fn_mk]

/-- An explicit finite coordinate expansion of the mixed tensor-polynomial dictionary. -/
theorem mixedTensorPolynomialEquiv_expansion
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q z : MvPolynomial (MixedVar n p q) k) =
      ∑ a : Fin p ⊕ Fin q → Fin n,
        C ((Basis.piTensorProduct (fun _ : Fin p ⊕ Fin q ↦ Pi.basisFun k (Fin n))).repr z a) *
          ∏ i : Fin p ⊕ Fin q, X (i, a i) := by
  classical
  let b := Basis.piTensorProduct (fun _ : Fin p ⊕ Fin q ↦ Pi.basisFun k (Fin n))
  conv_lhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, b,
    Basis.piTensorProduct_apply, mixedTensorPolynomialEquiv_basis, smul_eq_C_mul]

/-- The coefficient action of an independent linear map in each actual mixed slot. -/
def mixedLinearPullback (f : Fin p ⊕ Fin q → (Fin n → k) →ₗ[k] Fin n → k) :
    MvPolynomial (MixedVar n p q) k →ₐ[k] MvPolynomial (MixedVar n p q) k :=
  aeval fun x ↦ ∑ s : Fin n, C (f x.1 (Pi.basisFun k (Fin n) x.2) s) * X (x.1, s)

private theorem rename_coordinateLinearPullback
    (f : Fin p ⊕ Fin q → (Fin n → k) →ₗ[k] Fin n → k)
    (P : MvPolynomial (Σ _ : Fin p ⊕ Fin q, Fin n) k) :
    rename (mixedSigmaEquiv n p q) (coordinateLinearPullback f P) =
      mixedLinearPullback k n p q f (rename (mixedSigmaEquiv n p q) P) := by
  have he : (rename (mixedSigmaEquiv n p q)).comp (coordinateLinearPullback f) =
      (mixedLinearPullback k n p q f).comp (rename (mixedSigmaEquiv n p q)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [coordinateLinearPullback, mixedLinearPullback, mixedSigmaEquiv]
  exact congrArg (fun F ↦ F P) he

/-- The actual mixed polynomial equivalence intertwines independent coefficient actions. -/
theorem mixedTensorPolynomialEquiv_map
    (f : Fin p ⊕ Fin q → (Fin n → k) →ₗ[k] Fin n → k)
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q (PiTensorProduct.map f z) :
        MvPolynomial (MixedVar n p q) k) =
      mixedLinearPullback k n p q f (mixedTensorPolynomialEquiv k n p q z) := by
  change rename (mixedSigmaEquiv n p q)
    (multilinearTensorEquiv (k := k) (J := fun _ ↦ Fin n) (PiTensorProduct.map f z) :
      MvPolynomial (Σ _ : Fin p ⊕ Fin q, Fin n) k) = _
  rw [multilinearTensorEquiv_map, rename_coordinateLinearPullback]
  rfl

/-- Independent coefficient actions preserve the frozen mixed multilinear submodule. -/
theorem mixedLinearPullback_mem
    (f : Fin p ⊕ Fin q → (Fin n → k) →ₗ[k] Fin n → k)
    {P : MvPolynomial (MixedVar n p q) k}
    (hP : P.IsWeightedHomogeneous mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q))) :
    (mixedLinearPullback k n p q f P).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q)) := by
  obtain ⟨z, hz⟩ := (mixedTensorPolynomialEquiv k n p q).surjective ⟨P, hP⟩
  have he := mixedTensorPolynomialEquiv_map k n p q f z
  rw [congrArg Subtype.val hz] at he
  rw [← he]
  exact (mixedTensorPolynomialEquiv k n p q (PiTensorProduct.map f z)).property

/-- The precise coefficient maps for the frozen SL pullback: transpose on vectors,
and inverse without a transpose on covectors. -/
def mixedSLCoefficientMaps (U : Matrix.SpecialLinearGroup (Fin n) k) :
    Fin p ⊕ Fin q → (Fin n → k) →ₗ[k] Fin n → k :=
  Sum.elim (fun _ ↦ Matrix.toLin' (U : Matrix (Fin n) (Fin n) k).transpose)
    (fun _ ↦ Matrix.toLin'
      ((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k))

/-- The frozen polynomial pullback is exactly the coefficient substitution above. -/
theorem mixedPullback_eq_mixedLinearPullback (U : Matrix.SpecialLinearGroup (Fin n) k) :
    (mixedPullback U : MvPolynomial (MixedVar n p q) k →ₐ[k] _) =
      mixedLinearPullback k n p q (mixedSLCoefficientMaps k n p q U) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨x, r⟩
  cases x <;>
    simp [mixedPullback, mixedLinearPullback, mixedSLCoefficientMaps,
      Matrix.toLin'_apply, Pi.basisFun_apply]

/-- The exact frozen SL pullback transported from its tensor coefficient action. -/
theorem mixedTensorPolynomialEquiv_sl
    (U : Matrix.SpecialLinearGroup (Fin n) k)
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q
        (PiTensorProduct.map (mixedSLCoefficientMaps k n p q U) z) :
        MvPolynomial (MixedVar n p q) k) =
      mixedPullback U (mixedTensorPolynomialEquiv k n p q z) := by
  rw [mixedPullback_eq_mixedLinearPullback, mixedTensorPolynomialEquiv_map]

end Quiver.RepSpace.Spanning
