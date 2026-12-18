/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialRankNormalization
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determinantal detection of kernel-to-cokernel maps

## Main declarations

* `Matrix.range_adjugate_eq_ker_of_corank_one`: the adjugate spans the kernel line.
* `Matrix.ker_adjugate_eq_range_of_corank_one`: its kernel is the image hyperplane.
* `Matrix.adjugate_residue_ne_zero_iff`: the residue detects exactly the induced map.

Source: companion `local-extension-blocks-and-residues`, reduction of two length-one
resolutions to scalar maps at a transverse intersection. These statements are field algebra.
-/

public section

noncomputable section

namespace Matrix

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem adjugate_normal_entry (r : ℕ) :
    (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin 1) (Fin 1) K)).adjugate (Sum.inr 0) (Sum.inr 0) = 1 := by
  have hd : fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin 1) (Fin 1) K) =
      diagonal (fun a : Fin r ⊕ Fin 1 ↦ if a = Sum.inr 0 then 0 else 1) := by
    ext (i | i) (j | j) <;> simp [diagonal_apply, Matrix.one_apply, Fin.eq_zero]
  rw [hd, adjugate_diagonal, diagonal_apply_eq]
  apply Finset.prod_eq_one
  intro b hb
  exact ite_eq_right (Finset.ne_of_mem_erase hb)

/-- Corank one makes the adjugate nonzero, including the one-by-one zero matrix. -/
theorem adjugate_ne_zero_of_corank_one (A : Matrix I I K)
    (h : A.rank + 1 = Fintype.card I) : A.adjugate ≠ 0 := by
  obtain ⟨q⟩ := ConstantRankNormalization.exists_of_corank A 1 h
  intro hz
  have he : (q.left * A * q.right).adjugate = 0 := by
    simp only [adjugate_mul_distrib, hz, Matrix.mul_zero, Matrix.zero_mul]
  have he' := congrArg (fun M ↦ M.submatrix q.index.symm q.index.symm) he
  rw [← adjugate_submatrix_equiv_self, q.normal_reindex] at he'
  have hh := congrArg (fun M ↦ M (Sum.inr 0) (Sum.inr 0)) he'
  rw [adjugate_normal_entry] at hh
  exact one_ne_zero hh

omit [DecidableEq I] in
/-- Rank-nullity identifies the kernel line from the corank equation. -/
theorem finrank_ker_mulVecLin_of_corank_one (A : Matrix I I K)
    (h : A.rank + 1 = Fintype.card I) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = 1 := by
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card I at he
  lia

/-- The nonzero adjugate has image exactly the singular matrix's kernel line. -/
theorem range_adjugate_eq_ker_of_corank_one (A : Matrix I I K)
    (hdet : A.det = 0) (h : A.rank + 1 = Fintype.card I) :
    LinearMap.range A.adjugate.mulVecLin = LinearMap.ker A.mulVecLin := by
  have hle : LinearMap.range A.adjugate.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change A *ᵥ (A.adjugate *ᵥ x) = 0
    simp only [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_ker_mulVecLin_of_corank_one A h]
  have hne : A.adjugate.mulVecLin ≠ 0 := fun hz ↦ adjugate_ne_zero_of_corank_one A h
    (Matrix.toLin'.injective (hz.trans (map_zero Matrix.toLin').symm))
  exact Nat.one_le_iff_ne_zero.mpr fun hz ↦
    hne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))

/-- The adjugate kills exactly the original image, so it tests the cokernel faithfully. -/
theorem ker_adjugate_eq_range_of_corank_one (A : Matrix I I K)
    (hdet : A.det = 0) (h : A.rank + 1 = Fintype.card I) :
    LinearMap.ker A.adjugate.mulVecLin = LinearMap.range A.mulVecLin := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker A.adjugate.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change A.adjugate *ᵥ (A *ᵥ x) = 0
    simp only [mulVec_mulVec, adjugate_mul, hdet, zero_smul, zero_mulVec]
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  have he := A.adjugate.mulVecLin.finrank_range_add_finrank_ker
  rw [range_adjugate_eq_ker_of_corank_one A hdet h,
    finrank_ker_mulVecLin_of_corank_one A h, Module.finrank_pi] at he
  change Module.finrank K (LinearMap.ker A.adjugate.mulVecLin) ≤ A.rank
  lia

/-- At corank one, an adjugate residue is nonzero precisely when the induced
kernel-to-cokernel map is nonzero. This supplies the converse to raw-residue detection. -/
theorem adjugate_residue_ne_zero_iff (A : Matrix I I K) (B : Matrix J J K)
    (E : Matrix I J K) (hA : A.det = 0) (hB : B.det = 0)
    (hrA : A.rank + 1 = Fintype.card I) (hrB : B.rank + 1 = Fintype.card J) :
    A.adjugate * E * B.adjugate ≠ 0 ↔
      ∃ x : J → K, B *ᵥ x = 0 ∧ E *ᵥ x ∉ LinearMap.range A.mulVecLin := by
  constructor
  · intro hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    obtain ⟨j, hij⟩ := Function.ne_iff.mp hi
    exact exists_kernel_vector_of_adjugate_residue_ne_zero A B E hA hB i j hij
  · rintro ⟨x, hx, hEx⟩ hz
    have hx' : x ∈ LinearMap.range B.adjugate.mulVecLin := by
      rwa [range_adjugate_eq_ker_of_corank_one B hB hrB]
    obtain ⟨y, rfl⟩ := hx'
    apply hEx
    rw [← ker_adjugate_eq_range_of_corank_one A hA hrA]
    change A.adjugate *ᵥ (E *ᵥ (B.adjugate *ᵥ y)) = 0
    rw [mulVec_mulVec, mulVec_mulVec, hz, zero_mulVec]

omit [DecidableEq I] [DecidableEq J] in
/-- The actual map from the second kernel to the first cokernel induced by a block. -/
def kernelCokernelMap (A : Matrix I I K) (B : Matrix J J K) (E : Matrix I J K) :
    LinearMap.ker B.mulVecLin →ₗ[K] ((I → K) ⧸ LinearMap.range A.mulVecLin) :=
  (LinearMap.range A.mulVecLin).mkQ.comp
    (E.mulVecLin.comp (LinearMap.ker B.mulVecLin).subtype)

omit [DecidableEq I] [DecidableEq J] in
/-- A nonzero induced map is witnessed by a kernel vector whose image is not a boundary. -/
theorem kernelCokernelMap_ne_zero_iff (A : Matrix I I K) (B : Matrix J J K)
    (E : Matrix I J K) :
    kernelCokernelMap A B E ≠ 0 ↔
      ∃ x : J → K, B *ᵥ x = 0 ∧ E *ᵥ x ∉ LinearMap.range A.mulVecLin := by
  constructor
  · intro hn
    by_contra! h
    exact hn (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h x.val x.property))
  · rintro ⟨x, hx, hEx⟩ hz
    exact hEx ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hz ⟨x, hx⟩))

/-- The actual connecting map and the adjugate product have exactly the same nonvanishing
at corank one. This statement contains no chosen kernel or cokernel bases. -/
theorem kernelCokernelMap_ne_zero_iff_adjugate (A : Matrix I I K) (B : Matrix J J K)
    (E : Matrix I J K) (hA : A.det = 0) (hB : B.det = 0)
    (hrA : A.rank + 1 = Fintype.card I) (hrB : B.rank + 1 = Fintype.card J) :
    kernelCokernelMap A B E ≠ 0 ↔ A.adjugate * E * B.adjugate ≠ 0 :=
  (kernelCokernelMap_ne_zero_iff A B E).trans
    (adjugate_residue_ne_zero_iff A B E hA hB hrA hrB).symm

/-- A simple prime determinant factor forces corank one over any field-valued point
whose kernel is that principal prime. This eliminates generic smoothness as an input. -/
theorem rank_add_one_eq_card_of_simple_factor {k σ L : Type*}
    [Field k] [CharZero k] [Field L]
    (A : Matrix I I (MvPolynomial σ k)) (φ : MvPolynomial σ k →+* L)
    {f : MvPolynomial σ k} (hf : Irreducible f) (hdiv : f ∣ A.det)
    (hsimple : ¬ f * f ∣ A.det) (hker : ∀ P, φ P = 0 ↔ f ∣ P) :
    (A.map φ).rank + 1 = Fintype.card I := by
  have hdet : (A.map φ).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← φ.map_det]
    exact (hker A.det).mpr hdiv
  apply rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero _ hdet
  intro hz
  obtain ⟨a, ha⟩ := MvPolynomial.exists_not_dvd_pderiv_of_simple_factor hf hdiv hsimple
  apply ha
  apply (hker _).mp
  have hc (i j : I) : φ (A.adjugate j i) = 0 := by
    have he := congrArg (fun M ↦ M j i) (φ.map_adjugate A)
    change φ (A.adjugate j i) = (A.map φ).adjugate j i at he
    rw [he, hz]
    rfl
  simp only [pderiv_det, map_sum, map_mul, hc, zero_mul, Finset.sum_const_zero]

end Matrix
