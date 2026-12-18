/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # Factoring the bottom rows of a polynomial determinant -/

public section

open Polynomial

namespace Matrix

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The factor from the bottom rows is exact over every commutative ring. -/
theorem det_fromBlocks_X_mul (A : Matrix m m R[X]) (B : Matrix m n R[X])
    (C : Matrix n m R[X]) (D : Matrix n n R[X]) :
    (fromBlocks A ((X : R[X]) • B) ((X : R[X]) • C) ((X : R[X]) • D)).det =
      X ^ Fintype.card n * (fromBlocks A ((X : R[X]) • B) C D).det := by
  let v : m ⊕ n → R[X] := Sum.elim (fun _ ↦ 1) (fun _ ↦ X)
  have he : fromBlocks A ((X : R[X]) • B) ((X : R[X]) • C) ((X : R[X]) • D) =
      of (fun i j ↦ v i * fromBlocks A ((X : R[X]) • B) C D i j) := by
    ext (i | i) (j | j) <;> simp [v]
  rw [he, det_mul_column]
  simp [v, Fintype.prod_sum_type]

/-- There are no terms below the number of bottom rows. -/
theorem coeff_det_fromBlocks_X_mul_of_lt (A : Matrix m m R[X])
    (B : Matrix m n R[X]) (C : Matrix n m R[X]) (D : Matrix n n R[X])
    {d : ℕ} (hd : d < Fintype.card n) :
    (fromBlocks A ((X : R[X]) • B) ((X : R[X]) • C) ((X : R[X]) • D)).det.coeff d = 0 := by
  rw [det_fromBlocks_X_mul]
  simp only [coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hd)]

/-- The coefficient at the number of bottom rows is a block-triangular constant term. -/
theorem coeff_det_fromBlocks_X_mul (A : Matrix m m R[X])
    (B : Matrix m n R[X]) (C : Matrix n m R[X]) (D : Matrix n n R[X]) :
    (fromBlocks A ((X : R[X]) • B) ((X : R[X]) • C) ((X : R[X]) • D)).det.coeff (Fintype.card n) =
      (A.map constantCoeff).det * (D.map constantCoeff).det := by
  rw [det_fromBlocks_X_mul, coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self]
  change constantCoeff (fromBlocks A ((X : R[X]) • B) C D).det = _
  rw [(constantCoeff : R[X] →+* R).map_det]
  have he : (fromBlocks A ((X : R[X]) • B) C D).map constantCoeff =
      fromBlocks (A.map constantCoeff) 0 (C.map constantCoeff) (D.map constantCoeff) := by
    ext (i | i) (j | j) <;> simp
  change ((fromBlocks A ((X : R[X]) • B) C D).map constantCoeff).det = _
  rw [he, det_fromBlocks_zero₁₂]

/-- The first possible coefficient of a constant block matrix plus a linear deformation.
The upper-left pivot may be singular. -/
theorem coeff_det_block_deformation (A : Matrix m m R)
    (E : Matrix (m ⊕ n) (m ⊕ n) R) :
    ((fromBlocks A 0 0 0).map Polynomial.C + (X : R[X]) • E.map Polynomial.C).det.coeff
      (Fintype.card n) = A.det * E.toBlocks₂₂.det := by
  have he : (fromBlocks A 0 0 0).map Polynomial.C + (X : R[X]) • E.map Polynomial.C =
      fromBlocks (A.map Polynomial.C + (X : R[X]) • E.toBlocks₁₁.map Polynomial.C)
        ((X : R[X]) • E.toBlocks₁₂.map Polynomial.C)
        ((X : R[X]) • E.toBlocks₂₁.map Polynomial.C)
        ((X : R[X]) • E.toBlocks₂₂.map Polynomial.C) := by
    ext (i | i) (j | j) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  rw [he, coeff_det_fromBlocks_X_mul]
  congr 1 <;> congr 1 <;> ext i j <;> simp

/-- The corank-one range test in the explicit normal-form coordinates. -/
theorem coeff_det_normalForm_ne_zero {K : Type*} [Field K]
    (E : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) K) (f : m ⊕ Fin 1 → K)
    (hf : (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)).mulVec f = 0)
    (hE : E.mulVec f ∉ LinearMap.range
      (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)).mulVecLin) :
    ((fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)).map Polynomial.C +
      (X : K[X]) • E.map Polynomial.C).det.coeff 1 ≠ 0 := by
  classical
  have htop : ∀ i, f (Sum.inl i) = 0 := fun i ↦ by
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using
      congrFun hf (Sum.inl i)
  have he : E (Sum.inr 0) (Sum.inr 0) ≠ 0 := by
    intro hz
    apply hE
    refine ⟨E.mulVec f, ?_⟩
    ext (i | i)
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, htop, hz, Fin.eq_zero]
  have hc := coeff_det_block_deformation (1 : Matrix m m K) E
  simp only [Fintype.card_fin, det_one, one_mul, det_fin_one] at hc
  exact hc.trans_ne he

/-- A nonzero induced map from the kernel to the cokernel at corank one gives a
nonzero linear determinant coefficient. No characteristic assumption is required. -/
theorem coeff_det_add_X_smul_ne_zero_of_corank_one {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (D E : Matrix ι ι K)
    (hr : D.rank + 1 = Fintype.card ι) (f : ι → K) (hf : D.mulVec f = 0)
    (hE : E.mulVec f ∉ LinearMap.range D.mulVecLin) :
    (D.map Polynomial.C + (X : K[X]) • E.map Polynomial.C).det.coeff 1 ≠ 0 := by
  classical
  have hcor : Fintype.card ι - D.rank = 1 := by lia
  obtain ⟨V, U, e, hV, hU, hDU⟩ :
      ∃ (V U : Matrix ι ι K) (e : ι ≃ Fin D.rank ⊕ Fin 1),
        IsUnit V ∧ IsUnit U ∧ V * D * U = (fromBlocks 1 0 0 0).submatrix e e := by
    have hform := exists_rank_normal_form D
    rw [hcor] at hform
    exact hform
  let N := fromBlocks (1 : Matrix (Fin D.rank) (Fin D.rank) K) 0 0
    (0 : Matrix (Fin 1) (Fin 1) K)
  let E' := (V * E * U).submatrix e.symm e.symm
  have hN : (V * D * U).submatrix e.symm e.symm = N := by
    rw [hDU]
    ext i j
    simp [N]
  obtain ⟨g, hg⟩ := mulVec_surjective_iff_isUnit.mpr hU f
  have hv (M : Matrix ι ι K) (v : ι → K) :
      ((V * M * U).submatrix e.symm e.symm).mulVec (v ∘ e.symm) =
        (V.mulVec (M.mulVec (U.mulVec v))) ∘ e.symm := by
    rw [submatrix_mulVec_equiv]
    simp only [Equiv.symm_symm, Function.comp_def, Equiv.symm_apply_apply,
      mulVec_mulVec, Matrix.mul_assoc]
  have hNg : N.mulVec (g ∘ e.symm) = 0 := by
    rw [← hN, hv, hg, hf]
    simp
  have hEg : E'.mulVec (g ∘ e.symm) ∉ LinearMap.range N.mulVecLin := by
    rintro ⟨v, hvv⟩
    apply hE
    refine ⟨U.mulVec (v ∘ e), ?_⟩
    change D.mulVec (U.mulVec (v ∘ e)) = E.mulVec f
    apply mulVec_injective_of_isUnit hV
    change N.mulVec v = E'.mulVec (g ∘ e.symm) at hvv
    have hvv' : N.mulVec ((v ∘ e) ∘ e.symm) = E'.mulVec (g ∘ e.symm) := by
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using hvv
    change N.mulVec ((v ∘ e) ∘ e.symm) =
      ((V * E * U).submatrix e.symm e.symm).mulVec (g ∘ e.symm) at hvv'
    rw [← hN, hv, hv, hg] at hvv'
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hvv' (e i)
  have hn := coeff_det_normalForm_ne_zero E' (g ∘ e.symm) hNg hEg
  have hm : N.map Polynomial.C + (X : K[X]) • E'.map Polynomial.C =
      (V.map Polynomial.C * (D.map Polynomial.C + (X : K[X]) • E.map Polynomial.C) *
        U.map Polynomial.C).submatrix e.symm e.symm := by
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    refine Matrix.ext fun i j ↦ ?_
    have hnij := congrFun (congrFun hN i) j
    simpa only [E', submatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun z : K ↦ Polynomial.C z + X *
        Polynomial.C ((V * E * U).submatrix e.symm e.symm i j)) hnij.symm
  have hd : (N.map Polynomial.C + (X : K[X]) • E'.map Polynomial.C).det =
      Polynomial.C V.det *
        (D.map Polynomial.C + (X : K[X]) • E.map Polynomial.C).det * Polynomial.C U.det := by
    rw [hm, det_submatrix_equiv_self, det_mul, det_mul]
    congr 2 <;> exact (Polynomial.C.map_det _).symm
  intro hz
  apply hn
  rw [hd]
  simp only [coeff_mul_C, coeff_C_mul, hz, mul_zero, zero_mul]

end Matrix
