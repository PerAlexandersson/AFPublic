/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants after a block change of row coordinates

An invertible transformation identifies the top rows with a given map and
the bottom right block with the identity. The two determinants are associated.
-/

namespace Matrix

/-- A row transformation that makes the matrix block triangular with an identity
block preserves the determinant up to association with the other diagonal block. -/
public theorem associated_det_of_transformed_blocks {R m ι κ ν : Type} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
    (J : Matrix m (ι ⊕ ν) R) (D : Matrix κ ι R) (e : m ≃ ι ⊕ ν) (τ : κ ≃ ι)
    (E : (m → R) ≃ₗ[R] ((κ ⊕ ν) → R))
    (h₁ : ∀ (w : ι ⊕ ν → R) (i : κ), E (J *ᵥ w) (.inl i) = (D *ᵥ (w ∘ Sum.inl)) i)
    (h₂ : ∀ (v : ν → R) (j : ν), E (J *ᵥ (Sum.elim 0 v)) (.inr j) = v j) :
    Associated (J.submatrix id e).det (D.submatrix id τ).det := by
  classical
  let η : κ ⊕ ν ≃ ι ⊕ ν := Equiv.sumCongr τ (Equiv.refl ν)
  let δ : κ ⊕ ν ≃ m := η.trans e.symm
  let J' := J.submatrix δ η
  let D' := D.submatrix id τ
  let E' := (LinearEquiv.funCongrLeft R R δ.symm).trans E
  let T := LinearMap.toMatrix' E'.toLinearMap
  let M := T * J'
  have hJ : J'.det = (J.submatrix id e).det := by
    have hJ' : J' = (J.submatrix id e).submatrix δ δ := by
      ext i j
      change J (δ i) (η j) = J (δ i) (e (e.symm (η j)))
      rw [e.apply_symm_apply]
    rw [hJ', det_submatrix_equiv_self]
  have hT : IsUnit T.det := by
    change IsUnit (LinearMap.toMatrix' E'.toLinearMap).det
    rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
    exact (LinearEquiv.det E').isUnit
  have hM (w : κ ⊕ ν → R) : M *ᵥ w = E (J *ᵥ (w ∘ η.symm)) := by
    change (T * J') *ᵥ w = _
    rw [← mulVec_mulVec]
    change LinearMap.toMatrix' E'.toLinearMap *ᵥ (J.submatrix δ η *ᵥ w) = _
    rw [LinearMap.toMatrix'_mulVec, submatrix_mulVec_equiv]
    change E (((J *ᵥ (w ∘ η.symm)) ∘ δ) ∘ δ.symm) = _
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have htop (w : κ ⊕ ν → R) (i : κ) : (M *ᵥ w) (.inl i) = (D' *ᵥ (w ∘ Sum.inl)) i := by
    rw [hM, h₁]
    change (D *ᵥ ((w ∘ η.symm) ∘ Sum.inl)) i = (D.submatrix id τ *ᵥ (w ∘ Sum.inl)) i
    rw [submatrix_mulVec_equiv]
    rfl
  have hbottom (v : ν → R) (j : ν) : (M *ᵥ (Sum.elim 0 v)) (.inr j) = v j := by
    have h : (Sum.elim (0 : κ → R) v) ∘ η.symm = (Sum.elim 0 v : ι ⊕ ν → R) := by
      funext a
      cases a <;> rfl
    rw [hM, h]
    exact h₂ v j
  have h₁₁ : M.toBlocks₁₁ = D' := by
    ext i j
    have hc : Pi.single (Sum.inl j) (1 : R) ∘ (Sum.inl : κ → κ ⊕ ν) = Pi.single j 1 := by
      funext a
      simp [Pi.single_apply]
    have h := htop (Pi.single (Sum.inl j) 1) i
    rwa [mulVec_single_one, hc, mulVec_single_one] at h
  have h₁₂ : M.toBlocks₁₂ = 0 := by
    ext i j
    have hc : Pi.single (Sum.inr j) (1 : R) ∘ (Sum.inl : κ → κ ⊕ ν) = 0 := by
      funext a
      simp
    have h := htop (Pi.single (Sum.inr j) 1) i
    rwa [mulVec_single_one, hc, mulVec_zero] at h
  have h₂₂ : M.toBlocks₂₂ = 1 := by
    ext i j
    have hc : (Sum.elim 0 (Pi.single j (1 : R)) : κ ⊕ ν → R) = Pi.single (.inr j) 1 := by
      funext a
      cases a <;> simp [Pi.single_apply]
    have h := hbottom (Pi.single j 1) i
    rw [hc, mulVec_single_one] at h
    change M (.inr i) (.inr j) = (1 : Matrix ν ν R) i j
    change M (.inr i) (.inr j) = (Pi.single j (1 : R) : ν → R) i at h
    rw [h, Pi.single_apply, Matrix.one_apply]
  have hform : M = fromBlocks D' 0 M.toBlocks₂₁ 1 := by
    calc
      M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
        (fromBlocks_toBlocks M).symm
      _ = _ := by rw [h₁₁, h₁₂, h₂₂]
  have hdet : M.det = D'.det := by
    rw [hform, det_fromBlocks_zero₁₂, det_one, mul_one]
  change (T * J').det = (D.submatrix id τ).det at hdet
  rw [det_mul, hJ] at hdet
  rw [← hdet]
  exact associated_unit_mul_right _ _ hT

end Matrix
