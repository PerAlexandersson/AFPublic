/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearTensor
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockPolarization
public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Tactic

/-! # Tensor products of homogeneous polynomial blocks -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] {J : I → Type*} [∀ i, Finite (J i)]

/-- Combining the individual homogeneous exponent vectors gives the desired block weight. -/
theorem sigmaExponent_homogeneous (d : I → ℕ)
    (e : ∀ i, {s : J i →₀ ℕ // s.degree = d i}) :
    Finsupp.weight sigmaBlockWeight (sigmaExponent (fun i ↦ (e i).val)) = blockDegree d := by
  classical
  let _ (i : I) : Fintype (J i) := Fintype.ofFinite (J i)
  ext i
  rw [sigmaBlockWeight_apply, blockDegree_apply]
  simpa only [sigmaExponent_apply, Finsupp.degree_eq_sum] using (e i).property

/-- Exponents on the disjoint dependent blocks are exactly tuples of their
homogeneous exponent vectors. -/
def multihomogeneousExponentEquiv (d : I → ℕ) :
    (∀ i, {s : J i →₀ ℕ // s.degree = d i}) ≃
      {e : (Σ i, J i) →₀ ℕ // Finsupp.weight sigmaBlockWeight e = blockDegree d} where
  toFun e := ⟨sigmaExponent (fun i ↦ (e i).val), sigmaExponent_homogeneous d e⟩
  invFun e i := ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ e.val ⟨i, j⟩), by
    let _ (i : I) : Fintype (J i) := Fintype.ofFinite (J i)
    have h := congrArg (fun w : I →₀ ℕ ↦ w i) e.property
    rw [sigmaBlockWeight_apply, blockDegree_apply] at h
    simpa only [Finsupp.degree_eq_sum,
      Finsupp.coe_equivFunOnFinite_symm] using h⟩
  left_inv e := by
    funext i
    apply Subtype.ext
    ext j
    simp only [Finsupp.coe_equivFunOnFinite_symm, sigmaExponent_apply]
  right_inv e := by
    apply Subtype.ext
    ext ⟨i, j⟩
    simp only [sigmaExponent_apply, Finsupp.coe_equivFunOnFinite_symm]

/-- The basis of the arbitrary-degree block subspace is the product monomial basis. -/
def multihomogeneousPolynomialBasis (d : I → ℕ) :
    Module.Basis (∀ i, {s : J i →₀ ℕ // s.degree = d i}) k
      (weightedHomogeneousSubmodule k (sigmaBlockWeight (J := J)) (blockDegree d)) :=
  ((basisRestrictSupport k {e : (Σ i, J i) →₀ ℕ |
      Finsupp.weight sigmaBlockWeight e = blockDegree d}).reindex
    (multihomogeneousExponentEquiv (J := J) d).symm).map
    (LinearEquiv.ofEq _ _
      (weightedHomogeneousSubmodule_eq_finsupp_supported k (sigmaBlockWeight (J := J))
        (blockDegree d)).symm)

/-- The actual arbitrary-degree analogue of `multilinearTensorEquiv`. -/
def multihomogeneousTensorEquiv (d : I → ℕ) :
    (⨂[k] i, homogeneousSubmodule (J i) k (d i)) ≃ₗ[k]
      weightedHomogeneousSubmodule k (sigmaBlockWeight (J := J)) (blockDegree d) :=
  (Basis.piTensorProduct (fun i ↦ TauCeti.homogeneousMonomialBasis (d i))).repr.trans
    (multihomogeneousPolynomialBasis (k := k) (J := J) d).repr.symm

/-- The coordinate basis is sent to its full exponent monomial. -/
theorem multihomogeneousPolynomialBasis_coe (d : I → ℕ)
    (e : ∀ i, {s : J i →₀ ℕ // s.degree = d i}) :
    (multihomogeneousPolynomialBasis (k := k) d e : MvPolynomial (Σ i, J i) k) =
      monomial (sigmaExponent (fun i ↦ (e i).val)) 1 := by
  classical
  simp only [multihomogeneousPolynomialBasis, Module.Basis.map_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm]
  exact basisRestrictSupport_apply_coe _

/-- Pure monomial basis tensors map to the combined exponent vector. -/
theorem multihomogeneousTensorEquiv_basis (d : I → ℕ)
    (e : ∀ i, {s : J i →₀ ℕ // s.degree = d i}) :
    (multihomogeneousTensorEquiv (k := k) (J := J) d
      (Basis.piTensorProduct (fun i ↦ TauCeti.homogeneousMonomialBasis (d i)) e) :
        MvPolynomial (Σ i, J i) k) = monomial (sigmaExponent (fun i ↦ (e i).val)) 1 := by
  simp only [multihomogeneousTensorEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Module.Basis.repr_symm_single_one, multihomogeneousPolynomialBasis_coe]

private def blockProductMap (d : I → ℕ) :
    (⨂[k] i, homogeneousSubmodule (J i) k (d i)) →ₗ[k] MvPolynomial (Σ i, J i) k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k I (MvPolynomial (Σ i, J i) k)).compLinearMap
    (fun i ↦ (rename (Sigma.mk i)).toLinearMap.comp (homogeneousSubmodule (J i) k (d i)).subtype))

/-- The tensor equivalence multiplies the actual block polynomials after renaming
into the disjoint sigma-coordinate ring. -/
theorem multihomogeneousTensorEquiv_tprod (d : I → ℕ)
    (p : ∀ i, homogeneousSubmodule (J i) k (d i)) :
    (multihomogeneousTensorEquiv d (PiTensorProduct.tprod k p) : MvPolynomial (Σ i, J i) k) =
      ∏ i, rename (Sigma.mk i) (p i).val := by
  classical
  let b := Basis.piTensorProduct (fun i ↦
    TauCeti.homogeneousMonomialBasis (σ := J i) (R := k) (d i))
  have he :
      (weightedHomogeneousSubmodule k (sigmaBlockWeight (J := J)) (blockDegree d)).subtype.comp
      (multihomogeneousTensorEquiv d).toLinearMap = blockProductMap d := by
    apply b.ext
    intro e
    change (multihomogeneousTensorEquiv d (b e) : MvPolynomial (Σ i, J i) k) =
      blockProductMap d (b e)
    rw [multihomogeneousTensorEquiv_basis, Basis.piTensorProduct_apply]
    simp only [blockProductMap, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Submodule.subtype_apply, TauCeti.coe_homogeneousMonomialBasis, rename_monomial]
    exact monomial_sum_one (R := k) _ _
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    blockProductMap, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply] using
    LinearMap.congr_fun he (PiTensorProduct.tprod k p)

/-- The block tensor equivalence intertwines substitutions whenever their restrictions
commute with the actual inclusions of the homogeneous polynomial blocks. -/
theorem multihomogeneousTensorEquiv_map (d : I → ℕ)
    (f : ∀ i, homogeneousSubmodule (J i) k (d i) →ₗ[k]
      homogeneousSubmodule (J i) k (d i))
    (Φ : MvPolynomial (Σ i, J i) k →ₐ[k] MvPolynomial (Σ i, J i) k)
    (hf : ∀ i p, rename (Sigma.mk i) (f i p).val = Φ (rename (Sigma.mk i) p.val))
    (z : ⨂[k] i, homogeneousSubmodule (J i) k (d i)) :
    (multihomogeneousTensorEquiv d (PiTensorProduct.map f z) :
      MvPolynomial (Σ i, J i) k) = Φ (multihomogeneousTensorEquiv d z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c p =>
    simp only [map_smul, PiTensorProduct.map_tprod, Submodule.coe_smul,
      multihomogeneousTensorEquiv_tprod, hf, map_prod]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

end Quiver.RepSpace.Spanning
