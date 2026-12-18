/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAlgebra
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The lowest determinant term at a normalized corank stratum -/

public section

namespace Matrix

variable {σ I J R : Type*} [CommRing R]

/-- A determinant whose entries in row `i` have degree `w i` has degree `∑ i, w i`. -/
theorem isHomogeneous_det_of_rows [Fintype I] [DecidableEq I]
    (A : Matrix I I (MvPolynomial σ R)) (w : I → ℕ)
    (hA : ∀ i j, (A i j).IsHomogeneous (w i)) :
    A.det.IsHomogeneous (∑ i, w i) := by
  classical
  rw [← det_transpose, det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro π _
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i ↦ A i (π i)) w (fun i _ ↦ hA i (π i))
  have hs : (Equiv.Perm.sign π : MvPolynomial σ R) =
      MvPolynomial.C (Equiv.Perm.sign π : R) := by simp
  rw [hs]
  exact hp.C_mul _

/-- At `diag(I,0)`, the degree equal to the corank of `det(D₀+A)` is exactly the
determinant of the linear kernel-to-cokernel block. Every other determinant term
either has a zero residual row or uses strictly more than `card J` linear rows. -/
theorem coeff_det_normalized_corank [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (I ⊕ J) (I ⊕ J) (MvPolynomial σ R))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (d : σ →₀ ℕ)
    (hd : d.degree = Fintype.card J) :
    (Matrix.det ((fromBlocks (1 : Matrix I I R) 0 0 (0 : Matrix J J R)).map
        MvPolynomial.C + A)).coeff d = (Matrix.det A.toBlocks₂₂).coeff d := by
  classical
  let D₀ : Matrix (I ⊕ J) (I ⊕ J) (MvPolynomial σ R) :=
    (fromBlocks (1 : Matrix I I R) 0 0 (0 : Matrix J J R)).map MvPolynomial.C
  let B : Finset (I ⊕ J) := Finset.univ.image Sum.inr
  have hBcard : B.card = Fintype.card J := by
    simp only [B, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  have hD₀ (i j : I ⊕ J) : (D₀ i j).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hexp : Matrix.det (D₀ + A) =
      ∑ S : Finset (I ⊕ J), Matrix.det (S.piecewise A D₀) := by
    have h := (Matrix.detRowAlternating (n := I ⊕ J)
      (R := MvPolynomial σ R)).toMultilinearMap.map_add_univ A D₀
    change Matrix.det (A + D₀) =
      ∑ S : Finset (I ⊕ J), Matrix.det (S.piecewise A D₀) at h
    simpa only [add_comm] using h
  have hzero (S : Finset (I ⊕ J)) (hS : S ≠ B) :
      (Matrix.det (S.piecewise A D₀)).coeff d = 0 := by
    by_cases hres : ∀ j : J, Sum.inr j ∈ S
    · have hBS : B ⊆ S := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact hres j
      have hlt : Fintype.card J < S.card := by
        rw [← hBcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBS, hS.symm⟩)
      have hhom : (Matrix.det (S.piecewise A D₀)).IsHomogeneous S.card := by
        have h := isHomogeneous_det_of_rows (S.piecewise A D₀)
          (fun i ↦ if i ∈ S then 1 else 0) (fun i j ↦ by
            by_cases hi : i ∈ S
            · simpa only [Finset.piecewise, hi, ite_true] using hA i j
            · simpa only [Finset.piecewise, hi, ite_false] using hD₀ i j)
        simpa using h
      exact hhom.coeff_eq_zero (by rw [hd]; exact ne_of_lt hlt)
    · push Not at hres
      obtain ⟨j, hj⟩ := hres
      have hz : Matrix.det (S.piecewise A D₀) = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inr j)
        intro i
        cases i <;> simp [Finset.piecewise, hj, D₀, fromBlocks]
      rw [hz]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hbase : B.piecewise A D₀ =
      fromBlocks (1 : Matrix I I (MvPolynomial σ R)) 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
    ext i j
    cases i <;> cases j <;>
      simp [B, Finset.piecewise, D₀, fromBlocks, Matrix.one_apply, toBlocks₂₁, toBlocks₂₂]
  change (Matrix.det (D₀ + A)).coeff d = _
  rw [hexp]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single B (fun S _ hS ↦ hzero S hS) (by simp)]
  rw [hbase, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- The actual squarefree cycle coefficient of a normalized linear matrix family.
No assertion that higher-degree terms disappear from the polynomial is needed. -/
theorem coeff_det_normalized_cycle [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (I ⊕ J) (I ⊕ J) (MvPolynomial J R))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (next : Equiv.Perm J) (ρ : J → R)
    (hres : A.toBlocks₂₂ = fun i j ↦
      if next i = j then MvPolynomial.C (ρ i) * MvPolynomial.X i else 0) :
    (Matrix.det ((fromBlocks (1 : Matrix I I R) 0 0 (0 : Matrix J J R)).map
        MvPolynomial.C + A)).coeff
        (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) =
      (Equiv.Perm.sign next : R) * ∏ i, ρ i := by
  rw [coeff_det_normalized_corank A hA _ (by simp [Finsupp.degree_eq_sum]), hres]
  exact det_cycle_linear_coefficient next ρ

end Matrix
