/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Flat.Basic

/-!
# Constant exact rows under polynomial scalar extension

## Main declarations

* `constant_matrix_exact`
* `constant_matrix_surjective`
* `constant_matrix_injective`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k R A B C : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The basis coordinates of scalar extension of a finite coordinate space. -/
def constantExtensionCoordinates (A : Type*) [Fintype A] [DecidableEq A] :
    (R ⊗[k] (A → k)) ≃ₗ[R] (A → R) :=
  (Algebra.TensorProduct.basis R (Pi.basisFun k A)).equivFun

/-- A constant matrix after scalar extension is exactly its coefficientwise algebra map. -/
theorem constantExtensionCoordinates_comm (M : Matrix B A k) :
    (M.map (algebraMap k R)).mulVecLin.comp (constantExtensionCoordinates (k := k) A).toLinearMap =
      (constantExtensionCoordinates (k := k) B).toLinearMap.comp (M.mulVecLin.baseChange R) := by
  refine LinearMap.ext fun x ↦ ?_
  have h := (M.mulVecLin.baseChange R).toMatrix_mulVec_repr
    (Algebra.TensorProduct.basis R (Pi.basisFun k A))
    (Algebra.TensorProduct.basis R (Pi.basisFun k B)) x
  rw [LinearMap.toMatrix_baseChange] at h
  have hm : LinearMap.toMatrix' M.mulVecLin = M := LinearMap.toMatrix'_toLin' M
  rw [LinearMap.toMatrix_eq_toMatrix', hm] at h
  change (M.map (algebraMap k R)).mulVec
    ((Algebra.TensorProduct.basis R (Pi.basisFun k A)).equivFun x) =
      (Algebra.TensorProduct.basis R (Pi.basisFun k B)).equivFun (M.mulVecLin.baseChange R x)
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact h

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype C] in
/-- Exact constant matrix rows remain exact over any commutative k-algebra.
In particular the fixed kernel rows remain exact over the universal polynomial ring. -/
theorem constant_matrix_exact [Finite C] (M : Matrix B A k) (N : Matrix C B k)
    (h : Function.Exact M.mulVecLin N.mulVecLin) :
    Function.Exact (M.map (algebraMap k R)).mulVecLin (N.map (algebraMap k R)).mulVecLin := by
  classical
  let _ := Fintype.ofFinite C
  have he : Function.Exact (M.mulVecLin.baseChange R) (N.mulVecLin.baseChange R) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact R h
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (M.mulVecLin.baseChange R) (N.mulVecLin.baseChange R)
    (M.map (algebraMap k R)).mulVecLin (N.map (algebraMap k R)).mulVecLin
    (constantExtensionCoordinates (k := k) A).toLinearMap
    (constantExtensionCoordinates (k := k) B).toLinearMap
    (constantExtensionCoordinates (k := k) C).toLinearMap
    (constantExtensionCoordinates_comm M) (constantExtensionCoordinates_comm N)
    (constantExtensionCoordinates (k := k) A).surjective
    (constantExtensionCoordinates (k := k) B).bijective
    (constantExtensionCoordinates (k := k) C).injective).mp he

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
/-- A fixed surjective matrix remains surjective over the polynomial coefficient algebra. -/
theorem constant_matrix_surjective [Finite B] (M : Matrix B A k)
    (h : Function.Surjective M.mulVecLin) :
    Function.Surjective (M.map (algebraMap k R)).mulVecLin := by
  classical
  let _ := Fintype.ofFinite B
  have hs := M.mulVecLin.baseChange_surjective R h
  intro y
  obtain ⟨x, hx⟩ := hs ((constantExtensionCoordinates (k := k) B).symm y)
  refine ⟨constantExtensionCoordinates (k := k) A x, ?_⟩
  have he := LinearMap.congr_fun (constantExtensionCoordinates_comm M) x
  change (M.map (algebraMap k R)).mulVecLin _ =
    constantExtensionCoordinates (k := k) B (M.mulVecLin.baseChange R x) at he
  rwa [hx, LinearEquiv.apply_symm_apply] at he

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
/-- A fixed injective matrix remains injective over the polynomial coefficient algebra. -/
theorem constant_matrix_injective [Finite B] (M : Matrix B A k)
    (h : Function.Injective M.mulVecLin) :
    Function.Injective (M.map (algebraMap k R)).mulVecLin := by
  classical
  let _ := Fintype.ofFinite B
  have hi : Function.Injective (M.mulVecLin.baseChange R) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_preserves_injective_linearMap (M := R) M.mulVecLin h
  intro x y hxy
  apply (constantExtensionCoordinates (k := k) A).symm.injective
  apply hi
  apply (constantExtensionCoordinates (k := k) B).injective
  have hx := LinearMap.congr_fun (constantExtensionCoordinates_comm M)
    ((constantExtensionCoordinates (k := k) A).symm x)
  have hy := LinearMap.congr_fun (constantExtensionCoordinates_comm M)
    ((constantExtensionCoordinates (k := k) A).symm y)
  change (M.map (algebraMap k R)).mulVecLin
    (constantExtensionCoordinates (k := k) A ((constantExtensionCoordinates (k := k) A).symm x)) =
      constantExtensionCoordinates (k := k) B
        (M.mulVecLin.baseChange R ((constantExtensionCoordinates (k := k) A).symm x)) at hx
  change (M.map (algebraMap k R)).mulVecLin
    (constantExtensionCoordinates (k := k) A ((constantExtensionCoordinates (k := k) A).symm y)) =
      constantExtensionCoordinates (k := k) B
        (M.mulVecLin.baseChange R ((constantExtensionCoordinates (k := k) A).symm y)) at hy
  rw [LinearEquiv.apply_symm_apply] at hx hy
  exact hx.symm.trans (hxy.trans hy)

end Quiver.RepSpace.Spanning
