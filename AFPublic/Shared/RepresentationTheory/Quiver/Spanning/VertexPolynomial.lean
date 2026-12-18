/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexMixedFFT
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearCoordinates
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Vertex regrouping in actual mixed polynomial coordinates

## Main declarations

* `vertexMixedPolynomialEquiv`
* `vertexMixedPolynomialEquiv_map`
* `vertexMixedPolynomial_mem_contractionSpan`

Worksheet A3, issue144-7597811277.md and issue144-7599861785.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
Related tensor regrouping: upstream Tau Ceti d91980bd,
`TauCeti/LinearAlgebra/PiTensorProduct/Sigma.lean`. No source is vendored here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] {I : Type*} [Fintype I]
variable (d p q : I → ℕ)

/-- A vector or covector slot together with its vertex. -/
abbrev VertexMixedSlot := Σ i, Fin (p i) ⊕ Fin (q i)

/-- The actual coordinates in all local mixed blocks. -/
abbrev VertexMixedVar := Σ s : VertexMixedSlot p q, Fin (d s.1)

/-- Include one vertex's mixed coordinates into all vertex coordinates. -/
def vertexMixedVarInclusion (i : I) (x : MixedVar (d i) (p i) (q i)) :
    VertexMixedVar d p q := ⟨⟨i, x.1⟩, x.2⟩

/-- Regroup the local multilinear polynomial factors into the actual global polynomial space. -/
def vertexMixedPolynomialEquiv : (⨂[k] i, mixedMultilinearSpace k (d i) (p i) (q i)) ≃ₗ[k]
    weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun s : VertexMixedSlot p q ↦
      Fin (d s.1))) (squarefreeExponent (VertexMixedSlot p q)) :=
  (PiTensorProduct.congr (fun i ↦ (mixedTensorPolynomialEquiv k (d i) (p i) (q i)).symm)).trans
    (PiTensorProduct.sigmaEquiv.trans multilinearTensorEquiv)

/-- Multiply local polynomials after inserting their vertex tags. -/
def vertexMixedPolynomialProduct : (⨂[k] i, mixedMultilinearSpace k (d i) (p i) (q i)) →ₗ[k]
    MvPolynomial (VertexMixedVar d p q) k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k I _).compLinearMap
    (fun i ↦ (rename (vertexMixedVarInclusion d p q i)).toLinearMap.comp
      (mixedMultilinearSpace k (d i) (p i) (q i)).subtype))

/-- The tensor regrouping is literal multiplication of the local polynomials. -/
theorem vertexMixedPolynomialEquiv_coe
    (z : ⨂[k] i, mixedMultilinearSpace k (d i) (p i) (q i)) :
    (vertexMixedPolynomialEquiv k d p q z : MvPolynomial (VertexMixedVar d p q) k) =
      vertexMixedPolynomialProduct k d p q z := by
  let E := PiTensorProduct.congr (fun i ↦ mixedTensorPolynomialEquiv k (d i) (p i) (q i))
  have he : ((weightedHomogeneousSubmodule k (sigmaBlockWeight (J :=
      fun s : VertexMixedSlot p q ↦ Fin (d s.1)))
        (squarefreeExponent (VertexMixedSlot p q))).subtype.comp
          (vertexMixedPolynomialEquiv k d p q).toLinearMap).comp E.toLinearMap =
      (vertexMixedPolynomialProduct k d p q).comp E.toLinearMap := by
    refine PiTensorProduct.ext_sigma_tprod fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, PiTensorProduct.congr_tprod,
      vertexMixedPolynomialEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      PiTensorProduct.sigmaEquiv_tprod, multilinearTensorEquiv_tprod,
      vertexMixedPolynomialProduct, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Submodule.subtype_apply, mixedTensorPolynomialEquiv_tprod,
      map_prod, map_sum, map_mul, rename_C, rename_X, Fintype.prod_sigma,
      vertexMixedVarInclusion]
  obtain ⟨w, rfl⟩ := E.surjective z
  exact LinearMap.congr_fun he w

/-- A product of local tensors has the expected actual polynomial product. -/
theorem vertexMixedPolynomialEquiv_tprod
    (f : ∀ i, mixedMultilinearSpace k (d i) (p i) (q i)) :
    (vertexMixedPolynomialEquiv k d p q (PiTensorProduct.tprod k f) :
      MvPolynomial (VertexMixedVar d p q) k) =
        ∏ i, rename (vertexMixedVarInclusion d p q i) (f i) := by
  rw [vertexMixedPolynomialEquiv_coe]
  simp only [vertexMixedPolynomialProduct, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply]

/-- The frozen local SL substitutions acting on all vertex coordinate blocks. -/
def vertexMixedPullback (U : ∀ i, Matrix.SpecialLinearGroup (Fin (d i)) k) :
    MvPolynomial (VertexMixedVar d p q) k →ₐ[k] MvPolynomial (VertexMixedVar d p q) k :=
  aeval fun x ↦ match x.1.2 with
    | Sum.inl v => ∑ s, C ((U x.1.1 : Matrix _ _ k) x.2 s) *
        X ⟨⟨x.1.1, Sum.inl v⟩, s⟩
    | Sum.inr c => ∑ s, C (((U x.1.1)⁻¹ : Matrix.SpecialLinearGroup _ k) s x.2) *
        X ⟨⟨x.1.1, Sum.inr c⟩, s⟩

omit [Fintype I] in
/-- Including one vertex block commutes with its actual local SL substitution. -/
theorem vertexMixedPullback_rename
    (U : ∀ i, Matrix.SpecialLinearGroup (Fin (d i)) k) (i : I)
    (f : MvPolynomial (MixedVar (d i) (p i) (q i)) k) :
    vertexMixedPullback k d p q U (rename (vertexMixedVarInclusion d p q i) f) =
      rename (vertexMixedVarInclusion d p q i) (mixedPullback (U i) f) := by
  have he : (vertexMixedPullback k d p q U).comp
      (rename (vertexMixedVarInclusion d p q i)) =
        (rename (vertexMixedVarInclusion d p q i)).comp (mixedPullback (U i)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, r⟩
    cases s <;> simp [vertexMixedPullback, vertexMixedVarInclusion, mixedPullback]
  exact congrArg (fun F ↦ F f) he

/-- Polynomial regrouping transports the independent local SL operators. -/
theorem vertexMixedPolynomialEquiv_map
    (U : ∀ i, Matrix.SpecialLinearGroup (Fin (d i)) k)
    (z : ⨂[k] i, mixedMultilinearSpace k (d i) (p i) (q i)) :
    (vertexMixedPolynomialEquiv k d p q
      (PiTensorProduct.map (fun i ↦ mixedMultilinearOperator k (d i) (p i) (q i) (U i)) z) :
        MvPolynomial (VertexMixedVar d p q) k) =
      vertexMixedPullback k d p q U (vertexMixedPolynomialEquiv k d p q z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [map_smul, Submodule.coe_smul, PiTensorProduct.map_tprod,
      vertexMixedPolynomialEquiv_tprod, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (vertexMixedPullback_rename k d p q U i (f i)).symm
  | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]

omit [Fintype I] in
/-- The identity gauge acts as the identity on the actual local multilinear submodule. -/
theorem mixedMultilinearOperator_one (n r s : ℕ) :
    mixedMultilinearOperator k n r s 1 = LinearMap.id := by
  have he : (mixedPullback 1 : MvPolynomial (MixedVar n r s) k →ₐ[k] _) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨x, i⟩
    cases x <;> simp [mixedPullback, Matrix.one_apply]
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  exact congrArg (fun F ↦ F f.val) he

/-- The single-vertex tensor operator becomes a single-vertex polynomial substitution. -/
theorem vertexMixedPolynomialEquiv_axis [DecidableEq I] (i : I)
    (U : Matrix.SpecialLinearGroup (Fin (d i)) k)
    (z : ⨂[k] i, mixedMultilinearSpace k (d i) (p i) (q i)) :
    (vertexMixedPolynomialEquiv k d p q
      (tensorAxisMap i (mixedMultilinearOperator k (d i) (p i) (q i) U) z) :
        MvPolynomial (VertexMixedVar d p q) k) =
      vertexMixedPullback k d p q
        (Function.update (fun j ↦ (1 : Matrix.SpecialLinearGroup (Fin (d j)) k)) i U)
        (vertexMixedPolynomialEquiv k d p q z) := by
  have hm : (fun j ↦ mixedMultilinearOperator k (d j) (p j) (q j)
      (Function.update (fun j ↦ (1 : Matrix.SpecialLinearGroup (Fin (d j)) k)) i U j)) =
      Function.update (fun j ↦ (LinearMap.id : mixedMultilinearSpace k (d j) (p j) (q j) →ₗ[k]
        mixedMultilinearSpace k (d j) (p j) (q j))) i
          (mixedMultilinearOperator k (d i) (p i) (q i) U) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji, mixedMultilinearOperator_one]
  simpa only [hm, tensorAxisMap] using vertexMixedPolynomialEquiv_map k d p q
    (Function.update (fun j ↦ (1 : Matrix.SpecialLinearGroup (Fin (d j)) k)) i U) z

/-- Literal products of local mixed contractions, each linear in every local slot. -/
def vertexMixedContractionGenerators : Set (MvPolynomial (VertexMixedVar d p q) k) :=
  {h | ∃ f : ∀ i, mixedMultilinearSpace k (d i) (p i) (q i),
    (∀ i, ∃ D : MixedContraction (d i) (p i) (q i), mixedContractionPolynomial D = (f i).val) ∧
      ∏ i, rename (vertexMixedVarInclusion d p q i) (f i) = h}

/-- The local FFT and independent-factor theorem span the actual global polynomial fixed space. -/
theorem vertexMixedPolynomial_mem_contractionSpan [CharZero k] [IsAlgClosed k]
    (hd : ∀ i, 0 < d i)
    (f : weightedHomogeneousSubmodule k (sigmaBlockWeight (J :=
      fun s : VertexMixedSlot p q ↦ Fin (d s.1))) (squarefreeExponent (VertexMixedSlot p q)))
    (hf : ∀ U, vertexMixedPullback k d p q U f = f) :
    f.val ∈ Submodule.span k (vertexMixedContractionGenerators k d p q) := by
  classical
  let E := vertexMixedPolynomialEquiv k d p q
  let z := E.symm f
  have hz : z ∈ ⨅ i, operatorFixedSpace (fun U : Matrix.SpecialLinearGroup (Fin (d i)) k ↦
      tensorAxisMap i (mixedMultilinearOperator k (d i) (p i) (q i) U)) := by
    refine (Submodule.mem_iInf _).mpr fun i U ↦ E.injective (Subtype.ext ?_)
    rw [vertexMixedPolynomialEquiv_axis]
    simpa only [E, z, LinearEquiv.apply_symm_apply] using
      hf (Function.update (fun j ↦ (1 : Matrix.SpecialLinearGroup (Fin (d j)) k)) i U)
  rw [vertexMixedTensor_fixed_eq_span k d p q hd] at hz
  let L := (weightedHomogeneousSubmodule k (sigmaBlockWeight (J :=
    fun s : VertexMixedSlot p q ↦ Fin (d s.1)))
      (squarefreeExponent (VertexMixedSlot p q))).subtype.comp E.toLinearMap
  have hL : Submodule.map L (Submodule.span k {z | ∃ f : ∀ i,
      mixedMultilinearSpace k (d i) (p i) (q i),
      (∀ i, ∃ D : MixedContraction (d i) (p i) (q i),
        mixedContractionPolynomial D = (f i).val) ∧ PiTensorProduct.tprod k f = z}) ≤
      Submodule.span k (vertexMixedContractionGenerators k d p q) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro h ⟨t, ⟨g, hg, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨g, hg, (vertexMixedPolynomialEquiv_tprod k d p q g).symm⟩
  have he := hL (show L z ∈ Submodule.map L _ from ⟨z, hz, rfl⟩)
  simpa only [L, E, z, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Submodule.subtype_apply] using he

end Quiver.RepSpace.Spanning
