/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection

/-!
# Connecting maps and extraction of a standard arrow cochain

Source: companion `local-extension-blocks-and-residues`, identifying the extension class
with its kernel-line to cokernel-line residue at a transverse intersection.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

open Matrix

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
    {d e b : Q → ℕ}

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The extension differential depends linearly on the raw arrow cochain. -/
def extensionMatrixLinear :
    ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) →ₗ[k]
      Matrix (AIdx d b) (VIdx e b) k where
  toFun := extensionMatrix
  map_add' ξ ζ := by
    apply Matrix.ext
    intro a c
    simp only [extensionMatrix_apply, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, neg_add_rev, Matrix.add_apply]
    abel
  map_smul' c ξ := by
    ext a a'
    simp [extensionMatrix_apply, Finset.mul_sum, mul_left_comm]

variable [∀ v w : Q, Fintype (v ⟶ w)]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The actual adjugate product as a linear map of arrow coordinates. -/
def extensionResidueMap
    (A : Matrix (AIdx d b) (AIdx d b) k)
    (B : Matrix (AIdx e b) (AIdx e b) k) (τ : AIdx e b ≃ VIdx e b) :
    (AIdx d e → k) →ₗ[k] Matrix (AIdx d b) (AIdx e b) k where
  toFun ξ := A.adjugate *
    (extensionMatrixLinear (d := d) (e := e) (b := b)
      ((arrowCoords d e k).symm ξ)).submatrix id τ * B.adjugate
  map_add' ξ ζ := by
    simp only [map_add, Matrix.submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
  map_smul' c ξ := by
    change A.adjugate *
      (extensionMatrixLinear (d := d) (e := e) (b := b)
        ((arrowCoords d e k).symm (c • ξ))).submatrix id τ * B.adjugate =
        c • (A.adjugate *
          (extensionMatrixLinear (d := d) (e := e) (b := b)
            ((arrowCoords d e k).symm ξ)).submatrix id τ * B.adjugate)
    simp only [map_smul, Matrix.submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]

open scoped Classical in
/-- The linear map uses the original cochain differential, with its contravariant sign. -/
theorem extensionResidueMap_apply
    (A : Matrix (AIdx d b) (AIdx d b) k)
    (B : Matrix (AIdx e b) (AIdx e b) k) (τ : AIdx e b ≃ VIdx e b) (ξ : AIdx d e → k) :
    extensionResidueMap (d := d) (e := e) (b := b) A B τ ξ =
      A.adjugate * (extensionMatrix (b := b) ((arrowCoords d e k).symm ξ)).submatrix id τ *
        B.adjugate := rfl

open scoped Classical in
private theorem exists_single_ne_zero {K I V : Type*} [Field K] [Finite I] [DecidableEq I]
    [AddCommGroup V] [Module K V] (f : (I → K) →ₗ[K] V) (x : I → K) (hx : f x ≠ 0) :
    ∃ i, f (Pi.single i 1) ≠ 0 := by
  classical
  let := Fintype.ofFinite I
  by_contra! h
  apply hx
  have he : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    funext j
    simp [Pi.single_apply]
  rw [he, map_sum]
  simp only [map_smul, h, smul_zero, Finset.sum_const_zero]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero arbitrary-cochain residue has a nonzero entry for one standard cochain. -/
theorem exists_standard_residue
    (A : Matrix (AIdx d b) (AIdx d b) k)
    (B : Matrix (AIdx e b) (AIdx e b) k) (τ : AIdx e b ≃ VIdx e b)
    (ξ : ArrowMaps k Q
      (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k))
    (hξ : A.adjugate * (extensionMatrix (b := b) ξ).submatrix id τ * B.adjugate ≠ 0) :
    ∃ w : AIdx d e, ∃ a c,
      (A.adjugate * (extensionMatrix (b := b) ((arrowCoords d e k).symm
        (Pi.single w 1))).submatrix id τ * B.adjugate) a c ≠ 0 := by
  have hn : extensionResidueMap (d := d) (e := e) (b := b) A B τ
      (arrowCoords d e k ξ) ≠ 0 := by
    rw [extensionResidueMap_apply, LinearEquiv.symm_apply_apply]
    exact hξ
  obtain ⟨w, hw⟩ := exists_single_ne_zero
    (extensionResidueMap (d := d) (e := e) (b := b) A B τ) _ hn
  rw [extensionResidueMap_apply] at hw
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hw
  obtain ⟨c, hc⟩ := Function.ne_iff.mp ha
  refine ⟨w, a, c, ?_⟩
  simpa only [Matrix.zero_apply] using hc

end Quiver.RepSpace
