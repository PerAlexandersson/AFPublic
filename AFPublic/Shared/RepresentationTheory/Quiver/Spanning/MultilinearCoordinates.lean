/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearTensor
import Mathlib.Tactic

/-!
# Explicit multilinear coordinates and substitution

## Main declarations

* `multilinearTensorEquiv_basis`: actual coordinate monomials.
* `multilinearTensorEquiv_tprod`: products of linear coordinate forms.
* `multilinearTensorEquiv_map`: transport of independent block substitutions.
* `coordinateLinearPullback_mem`: preservation of the actual multilinear submodule.

This supplies the coordinate/action dictionary for worksheet A3.
Reference: SVdB arXiv:math/9907174v1, Section 2; issue144-7594089647.md.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

private theorem basisRestrictSupport_coe {σ : Type*} (S : Set (σ →₀ ℕ)) (e : S) :
    (basisRestrictSupport k S e : MvPolynomial σ k) = monomial e.val 1 := by
  change ((AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) S).symm (Finsupp.single e 1) :
    MvPolynomial σ k) = monomial e.val 1
  apply (AddMonoidAlgebra.coeffLinearEquiv k).injective
  change ((Finsupp.supportedEquivFinsupp (R := k) (M := k) S).symm (Finsupp.single e 1) :
    (σ →₀ ℕ) →₀ k) = Finsupp.single e.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single (R := k) (M := k) S e 1

/-- The basis vector for an assignment is its actual coordinate monomial. -/
theorem multilinearPolynomialBasis_coe (a : ∀ i, J i) :
    (multilinearPolynomialBasis (k := k) a : MvPolynomial (Σ i, J i) k) =
      monomial (assignmentExponent a) 1 := by
  classical
  simp only [multilinearPolynomialBasis, Module.Basis.map_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm]
  exact basisRestrictSupport_coe _ _

/-- The tensor-coordinate equivalence maps a pure coordinate basis tensor to its monomial. -/
theorem multilinearTensorEquiv_basis (a : ∀ i, J i) :
    (multilinearTensorEquiv (k := k) (PiTensorProduct.tprod k
      (fun i ↦ Pi.basisFun k (J i) (a i))) : MvPolynomial (Σ i, J i) k) =
        monomial (assignmentExponent a) 1 := by
  rw [← Basis.piTensorProduct_apply]
  simp only [multilinearTensorEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Module.Basis.repr_symm_single_one, multilinearPolynomialBasis_coe]

omit [∀ i, Fintype (J i)] in
/-- The selected-entry monomial is the product of those actual coordinate variables. -/
theorem monomial_assignmentExponent (a : ∀ i, J i) :
    (monomial (assignmentExponent a) 1 : MvPolynomial (Σ i, J i) k) =
      ∏ i, X ⟨i, a i⟩ := by
  simp only [assignmentExponent, sigmaExponent, Finsupp.mapDomain_single,
    monomial_sum_one, ← X_pow_eq_monomial, pow_one]

/-- The coordinate map on a pure tensor is the product of its linear coordinate forms. -/
theorem multilinearTensorEquiv_tprod (v : ∀ i, J i → k) :
    (multilinearTensorEquiv (k := k) (PiTensorProduct.tprod k v) :
        MvPolynomial (Σ i, J i) k) = ∏ i, ∑ j : J i, C (v i j) * X ⟨i, j⟩ := by
  classical
  let b := Basis.piTensorProduct (fun i ↦ Pi.basisFun k (J i))
  have hs : (multilinearTensorEquiv (k := k) (PiTensorProduct.tprod k v) :
      MvPolynomial (Σ i, J i) k) =
      ∑ a : ∀ i, J i, (∏ i, v i (a i)) • monomial (assignmentExponent a) 1 := by
    conv_lhs => rw [← b.sum_repr (PiTensorProduct.tprod k v)]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, b,
      Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, Basis.piTensorProduct_apply,
      multilinearTensorEquiv_basis]
  rw [hs, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [monomial_assignmentExponent, smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod]

/-- Substitute the transpose-coordinate action of a family of block endomorphisms. -/
def coordinateLinearPullback (f : ∀ i, (J i → k) →ₗ[k] J i → k) :
    MvPolynomial (Σ i, J i) k →ₐ[k] MvPolynomial (Σ i, J i) k :=
  aeval fun x ↦ ∑ j : J x.1,
    C (f x.1 (Pi.basisFun k (J x.1) x.2) j) * X ⟨x.1, j⟩

private theorem coordinateLinearPullback_prod (f : ∀ i, (J i → k) →ₗ[k] J i → k)
    (v : ∀ i, J i → k) :
    coordinateLinearPullback f (∏ i, ∑ j : J i, C (v i j) * X ⟨i, j⟩) =
      ∏ i, ∑ j : J i, C (f i (v i) j) * X ⟨i, j⟩ := by
  classical
  simp only [coordinateLinearPullback, map_prod, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hf (t : J i) : f i (v i) t =
      ∑ j : J i, v i j * f i (Pi.basisFun k (J i) j) t := by
    have he := congrArg (fun w : J i → k ↦ f i w t)
      ((Pi.basisFun k (J i)).sum_repr (v i))
    simpa only [map_sum, map_smul, Pi.basisFun_repr, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using he.symm
  simp_rw [hf]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc, algebraMap_eq]
  rw [Finset.sum_comm]

/-- The coordinate equivalence intertwines arbitrary independent linear block substitutions. -/
theorem multilinearTensorEquiv_map (f : ∀ i, (J i → k) →ₗ[k] J i → k)
    (z : ⨂[k] i, J i → k) :
    (multilinearTensorEquiv (k := k) (PiTensorProduct.map f z) :
      MvPolynomial (Σ i, J i) k) =
        coordinateLinearPullback f (multilinearTensorEquiv (k := k) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod, Submodule.coe_smul,
      multilinearTensorEquiv_tprod, coordinateLinearPullback_prod]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

/-- Independent linear substitutions preserve the actual multilinear submodule. -/
theorem coordinateLinearPullback_mem (f : ∀ i, (J i → k) →ₗ[k] J i → k)
    {p : MvPolynomial (Σ i, J i) k}
    (hp : p ∈ weightedHomogeneousSubmodule k sigmaBlockWeight (squarefreeExponent I)) :
    coordinateLinearPullback f p ∈
      weightedHomogeneousSubmodule k sigmaBlockWeight (squarefreeExponent I) := by
  obtain ⟨z, hz⟩ := (multilinearTensorEquiv (k := k) (I := I) (J := J)).surjective ⟨p, hp⟩
  have hz' := congrArg Subtype.val hz
  have he := multilinearTensorEquiv_map f z
  rw [hz'] at he
  rw [← he]
  exact (multilinearTensorEquiv (k := k) (PiTensorProduct.map f z)).property

end Quiver.RepSpace.Spanning
