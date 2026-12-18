/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorHomCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorSLSpanning
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SchurWeylBridge
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Actual mixed polynomial invariants as tensor intertwiners

## Main declarations

* `mixedPolynomialHomEquiv_invariant_iff`: the two actual fixed-space conditions.
* `homMixedPolynomial_map_tensorSLHom`: equality of the polynomial submodules.
* `mixedInvariant_eq_span_volume_insertions`: the nonnegative difference span.
* `mixedInvariant_eq_span_volume_contractions`: the negative difference span.
* `mixedInvariant_degree_balance`: central divisibility for actual polynomials.

The spans use polynomial images of the concrete normalized volume maps.
Identification of those images with the frozen contraction products is a further
step; no witness of `MixedTensorFFTInput` is asserted in this module.

Worksheet A3 in issue144-7594089647.md and issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] (n p q : ℕ)

/-- The transpose-parameter tensor action needed by the frozen polynomial convention. -/
def mixedSLTensorAction (U : Matrix.SpecialLinearGroup (Fin n) k) :
    Module.End k (⨂[k] _ : Fin p, Fin n → k) :=
  PiTensorProduct.map (fun _ : Fin p ↦ Matrix.toLin'
    (U : Matrix (Fin n) (Fin n) k).transpose)

/-- The inverse special-linear parameter supplies the inverse tensor operator. -/
theorem mixedSLTensorAction_inv_comp (U : Matrix.SpecialLinearGroup (Fin n) k) :
    (mixedSLTensorAction k n p U⁻¹).comp (mixedSLTensorAction k n p U) = LinearMap.id := by
  have he : (Matrix.toLin'
      (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).transpose)).comp
        (Matrix.toLin' (U : Matrix (Fin n) (Fin n) k).transpose) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one, Matrix.toLin'_one]
  simp only [mixedSLTensorAction, ← PiTensorProduct.map_comp, he, PiTensorProduct.map_id]

/-- The inverse also cancels in the opposite order. -/
theorem mixedSLTensorAction_comp_inv (U : Matrix.SpecialLinearGroup (Fin n) k) :
    (mixedSLTensorAction k n p U).comp (mixedSLTensorAction k n p U⁻¹) = LinearMap.id := by
  simpa only [inv_inv] using mixedSLTensorAction_inv_comp k n p U⁻¹

/-- The coefficient dictionary sends the actual SL tensor action to conjugation
between its two tensor powers, with the transpose parameter retained. -/
theorem tensorHomCoordinates_sl
    (U : Matrix.SpecialLinearGroup (Fin n) k)
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    tensorHomCoordinates k n (Fin p) (Fin q)
        (PiTensorProduct.map (mixedSLCoefficientMaps k n p q U) z) =
      (mixedSLTensorAction k n p U).comp
        ((tensorHomCoordinates k n (Fin p) (Fin q) z).comp
          (mixedSLTensorAction k n q U⁻¹)) := by
  simpa only [mixedSLCoefficientMaps, mixedSLTensorAction,
    LinearMap.toMatrix'_toLin'] using
    tensorHomCoordinates_map_factors k n (Fin p) (Fin q)
      (fun _ ↦ Matrix.toLin' (U : Matrix (Fin n) (Fin n) k).transpose)
      (fun _ ↦ Matrix.toLin'
        ((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)) z

/-- Fixed actual mixed polynomials correspond exactly to intertwiners of the
transpose-parameter SL actions. -/
theorem mixedTensorPolynomial_invariant_iff
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q z : MvPolynomial (MixedVar n p q) k) ∈
        mixedInvariantSpace n p q ↔
      ∀ U : Matrix.SpecialLinearGroup (Fin n) k,
        (mixedSLTensorAction k n p U).comp (tensorHomCoordinates k n (Fin p) (Fin q) z) =
          (tensorHomCoordinates k n (Fin p) (Fin q) z).comp (mixedSLTensorAction k n q U) := by
  constructor
  · intro hz U
    have he : PiTensorProduct.map (mixedSLCoefficientMaps k n p q U) z = z := by
      refine (mixedTensorPolynomialEquiv k n p q).injective (Subtype.ext ?_)
      exact (mixedTensorPolynomialEquiv_sl k n p q U z).trans (hz U)
    have hT := tensorHomCoordinates_sl k n p q U z
    rw [he] at hT
    simpa only [LinearMap.comp_assoc, mixedSLTensorAction_inv_comp,
      LinearMap.comp_id] using congrArg (fun L ↦ L.comp (mixedSLTensorAction k n q U)) hT.symm
  · intro hz U
    have he : PiTensorProduct.map (mixedSLCoefficientMaps k n p q U) z = z := by
      apply (tensorHomCoordinates k n (Fin p) (Fin q)).injective
      rw [tensorHomCoordinates_sl, ← LinearMap.comp_assoc, hz U,
        LinearMap.comp_assoc, mixedSLTensorAction_comp_inv, LinearMap.comp_id]
    rw [← mixedTensorPolynomialEquiv_sl, he]

/-- Quantifying over transpose-parameter special-linear matrices is exactly
quantifying over all determinant-one linear endomorphisms. -/
theorem mixedSL_intertwiner_iff
    (T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k) :
    (∀ U : Matrix.SpecialLinearGroup (Fin n) k,
      (mixedSLTensorAction k n p U).comp T = T.comp (mixedSLTensorAction k n q U)) ↔
        T ∈ tensorSLHom k n p q := by
  constructor
  · intro hT f hf
    let U : Matrix.SpecialLinearGroup (Fin n) k :=
      ⟨(LinearMap.toMatrix' f).transpose, by
        rw [Matrix.det_transpose, LinearMap.det_toMatrix', hf]⟩
    simpa only [mixedSLTensorAction, U, Matrix.transpose_transpose,
      Matrix.toLin'_toMatrix'] using hT U
  · intro hT U
    apply hT (Matrix.toLin' (U : Matrix (Fin n) (Fin n) k).transpose)
    rw [LinearMap.det_toLin', Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe]

/-- The actual frozen SL fixed-space condition transported to its tensor-Hom submodule. -/
theorem mixedTensorPolynomial_invariant_iff_mem_tensorSLHom
    (z : ⨂[k] _ : Fin p ⊕ Fin q, Fin n → k) :
    (mixedTensorPolynomialEquiv k n p q z : MvPolynomial (MixedVar n p q) k) ∈
        mixedInvariantSpace n p q ↔
      tensorHomCoordinates k n (Fin p) (Fin q) z ∈ tensorSLHom k n p q := by
  rw [mixedTensorPolynomial_invariant_iff, mixedSL_intertwiner_iff]

/-- The dictionary on the actual frozen multilinear polynomial submodule. -/
def mixedPolynomialHomEquiv :
    weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
        (squarefreeExponent (Fin p ⊕ Fin q)) ≃ₗ[k]
      ((⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k) :=
  (mixedTensorPolynomialEquiv k n p q).symm.trans
    (tensorHomCoordinates k n (Fin p) (Fin q))

/-- The polynomial-to-Hom equivalence identifies the two actual fixed spaces. -/
theorem mixedPolynomialHomEquiv_invariant_iff
    (P : weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
      (squarefreeExponent (Fin p ⊕ Fin q))) :
    (P : MvPolynomial (MixedVar n p q) k) ∈ mixedInvariantSpace n p q ↔
      mixedPolynomialHomEquiv k n p q P ∈ tensorSLHom k n p q := by
  obtain ⟨z, rfl⟩ := (mixedTensorPolynomialEquiv k n p q).surjective P
  simpa only [mixedPolynomialHomEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply] using
    mixedTensorPolynomial_invariant_iff_mem_tensorSLHom k n p q z

/-- Interpret a tensor-power map as an actual multilinear mixed polynomial. -/
def homMixedPolynomial :
    ((⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k) →ₗ[k]
      MvPolynomial (MixedVar n p q) k :=
  (weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
    (squarefreeExponent (Fin p ⊕ Fin q))).subtype.comp
      (mixedPolynomialHomEquiv k n p q).symm.toLinearMap

/-- The actual mixed fixed space is the image of the proved tensor intertwiner submodule. -/
theorem homMixedPolynomial_map_tensorSLHom :
    (tensorSLHom k n p q).map (homMixedPolynomial k n p q) =
      mixedInvariantSpace n p q ⊓ weightedHomogeneousSubmodule k mixedSlotWeight
        (squarefreeExponent (Fin p ⊕ Fin q)) := by
  ext P
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ((mixedPolynomialHomEquiv k n p q).symm T).property⟩
    change ((mixedPolynomialHomEquiv k n p q).symm T :
      MvPolynomial (MixedVar n p q) k) ∈ mixedInvariantSpace n p q
    refine (mixedPolynomialHomEquiv_invariant_iff k n p q
      ((mixedPolynomialHomEquiv k n p q).symm T)).mpr ?_
    rw [LinearEquiv.apply_symm_apply]
    exact hT
  · rintro ⟨hf, hd⟩
    refine ⟨mixedPolynomialHomEquiv k n p q ⟨P, hd⟩,
      (mixedPolynomialHomEquiv_invariant_iff k n p q ⟨P, hd⟩).mp hf, ?_⟩
    simp only [homMixedPolynomial, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply]

variable [IsAlgClosed k] [CharZero k]

/-- Actual multilinear SL invariant polynomials are spanned by the polynomial images
of permutation translates of concrete repeated-volume insertions. -/
theorem mixedInvariant_eq_span_volume_insertions (hn : 0 < n) (m : ℕ) :
    mixedInvariantSpace n (volumeTensorDegree n q m) q ⊓
        weightedHomogeneousSubmodule k mixedSlotWeight
          (squarefreeExponent (Fin (volumeTensorDegree n q m) ⊕ Fin q)) =
      Submodule.span k (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n q m)) ↦
        homMixedPolynomial k n (volumeTensorDegree n q m) q
          ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
            (repeatedVolumeInsertion k n q m))) := by
  rw [← homMixedPolynomial_map_tensorSLHom, tensorSLHom_eq_span_insertions k n q hn m,
    Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def]

/-- The analogous actual polynomial span for the negative degree difference. -/
theorem mixedInvariant_eq_span_volume_contractions (hn : 0 < n) (m : ℕ) :
    mixedInvariantSpace n p (volumeTensorDegree n p m) ⊓
        weightedHomogeneousSubmodule k mixedSlotWeight
          (squarefreeExponent (Fin p ⊕ Fin (volumeTensorDegree n p m))) =
      Submodule.span k (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n p m)) ↦
        homMixedPolynomial k n p (volumeTensorDegree n p m)
          ((repeatedVolumeContraction k n p m).comp
            (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ))) := by
  rw [← homMixedPolynomial_map_tensorSLHom, tensorSLHom_eq_span_contractions k n p hn m,
    Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def]

/-- Central degree balance for the actual frozen polynomial invariants. -/
theorem mixedInvariant_degree_balance (hn : 0 < n)
    {P : MvPolynomial (MixedVar n p q) k}
    (hf : P ∈ mixedInvariantSpace n p q)
    (hd : P.IsWeightedHomogeneous mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q)))
    (hP : P ≠ 0) : (n : ℤ) ∣ (p : ℤ) - (q : ℤ) := by
  let P' : weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
      (squarefreeExponent (Fin p ⊕ Fin q)) := ⟨P, hd⟩
  have hP' : P' ≠ 0 := fun he ↦ hP (congrArg Subtype.val he)
  have hT : mixedPolynomialHomEquiv k n p q P' ≠ 0 := fun he ↦
    hP' ((mixedPolynomialHomEquiv k n p q).injective (by simpa only [map_zero] using he))
  exact tensor_intertwiner_degree_balance hn _ hT
    ((mixedPolynomialHomEquiv_invariant_iff k n p q P').mp hf)

end Quiver.RepSpace.Spanning
