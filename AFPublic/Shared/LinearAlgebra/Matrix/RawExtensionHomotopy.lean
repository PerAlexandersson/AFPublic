/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.DoubleAdjugate
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle

/-! # The exact raw matrix complex and its unique homotopies -/

@[expose] public section

noncomputable section

namespace Matrix

variable {R I J : Type*} [CommRing R] [IsDomain R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The first arrow in the raw matrix extension complex. -/
def rawMatrixHomotopy (A : Matrix I I R) (B : Matrix J J R) :
    Matrix I J R →ₗ[R] (Matrix I J R × Matrix I J R) where
  toFun L := (L * B, -(A * L))
  map_add' L M := by
    apply Prod.ext
    · exact Matrix.add_mul L M B
    · change -(A * (L + M)) = -(A * L) + -(A * M)
      rw [Matrix.mul_add]
      abel
  map_smul' _ _ := by simp [Matrix.smul_mul, Matrix.mul_smul, smul_neg]

omit [IsDomain R] [DecidableEq I] [DecidableEq J] in
/-- The two maps compose to zero, with the displayed sign. -/
theorem rawMatrixBoundary_homotopy (A : Matrix I I R) (B : Matrix J J R)
    (L : Matrix I J R) : rawMatrixBoundary A B (rawMatrixHomotopy A B L) = 0 := by
  simp [rawMatrixBoundary, rawMatrixHomotopy, Matrix.neg_mul, Matrix.mul_assoc]

omit [DecidableEq J] in
/-- Nonzero determinant of A gives uniqueness of a homotopy. -/
theorem rawMatrixHomotopy_injective (A : Matrix I I R) (B : Matrix J J R)
    (hA : A.det ≠ 0) : Function.Injective (rawMatrixHomotopy A B) := by
  intro L M h
  apply left_matrix_cancel_of_det_ne_zero A hA
  exact neg_injective (congrArg Prod.snd h)

omit [IsDomain R] in
/-- The double-adjugate formula on a polynomial boundary. -/
theorem double_adjugate_boundary (A : Matrix I I R) (B : Matrix J J R)
    (S T : Matrix I J R) :
    A.adjugate * (A * S + T * B) * B.adjugate =
      A.det • (S * B.adjugate) + B.det • (A.adjugate * T) := by
  have he := adjugate_extension_boundary A B (-S) T
  simpa only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_neg_eq_add, add_comm] using he

/-- Coprimality is enough for exactness of the entire free matrix complex. -/
theorem rawMatrixBoundary_kernel_eq_unique_homotopy [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0)
    (hc : IsRelPrime A.det B.det) (P : Matrix I J R × Matrix I J R) :
    rawMatrixBoundary A B P = 0 ↔ ∃! L, rawMatrixHomotopy A B L = P := by
  rcases P with ⟨S, T⟩
  constructor
  · intro hzero
    have he := congrArg (fun Z ↦ A.adjugate * Z * B.adjugate) hzero
    change A.adjugate * (A * S + T * B) * B.adjugate = _ at he
    rw [double_adjugate_boundary, Matrix.mul_zero, Matrix.zero_mul] at he
    have hd (i : I) (j : J) : A.det ∣ (A.adjugate * T) i j := by
      apply hc.dvd_of_dvd_mul_left
      refine ⟨-(S * B.adjugate) i j, ?_⟩
      have h := congrFun (congrFun he i) j
      change A.det * (S * B.adjugate) i j + B.det * (A.adjugate * T) i j = 0 at h
      linear_combination h
    choose K₀ hK using hd
    let K : Matrix I J R := K₀
    have hk : A.det • K = A.adjugate * T := by
      ext i j
      exact (hK i j).symm
    have hAK : A * K = T := by
      have h := congrArg (fun Z ↦ A * Z) hk
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul] at h
      ext i j
      exact mul_left_cancel₀ hA (congrFun (congrFun h i) j)
    have hs : S + K * B = 0 := by
      apply left_matrix_cancel_of_det_ne_zero A hA
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hAK, Matrix.mul_zero]
      exact hzero
    have hS : (-K) * B = S := by
      rw [Matrix.neg_mul]
      exact (eq_neg_of_add_eq_zero_left hs).symm
    refine ⟨-K, ?_, ?_⟩
    · apply Prod.ext
      · exact hS
      · change -(A * -K) = T
        rw [Matrix.mul_neg, neg_neg, hAK]
    · intro L hL
      apply rawMatrixHomotopy_injective A B hA
      exact hL.trans (by
        apply Prod.ext
        · exact hS.symm
        · change T = -(A * -K)
          rw [Matrix.mul_neg, neg_neg, hAK])
  · rintro ⟨L, hL, _⟩
    rw [← hL, rawMatrixBoundary_homotopy]

/-- The raw free complex is exact at its middle term. -/
theorem rawMatrixHomotopy_exact [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0)
    (hc : IsRelPrime A.det B.det) :
    Function.Exact (rawMatrixHomotopy A B) (rawMatrixBoundary A B) := by
  intro P
  rw [rawMatrixBoundary_kernel_eq_unique_homotopy A B hA hc P]
  exact ⟨fun ⟨L, hL, _⟩ ↦ ⟨L, hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L, hL, fun M hM ↦ (rawMatrixHomotopy_injective A B hA)
      (hM.trans hL.symm)⟩⟩

variable {ι : Type*}

/-- The unique homotopy between any two local polynomial boundary expressions,
viewed in a common domain containing the chart rings. -/
def boundaryHomotopyCocycle [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0)
    (hc : IsRelPrime A.det B.det) (P : ι → Matrix I J R × Matrix I J R)
    (hP : ∀ i j, rawMatrixBoundary A B (P j) = rawMatrixBoundary A B (P i))
    (i j : ι) : Matrix I J R :=
  Classical.choose ((rawMatrixBoundary_kernel_eq_unique_homotopy A B hA hc (P j - P i)).mp
    (by rw [map_sub, hP i j, sub_self]))

/-- The cocycle is the actual difference of the chosen local splittings. -/
theorem boundaryHomotopyCocycle_spec [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0)
    (hc : IsRelPrime A.det B.det) (P : ι → Matrix I J R × Matrix I J R)
    (hP : ∀ i j, rawMatrixBoundary A B (P j) = rawMatrixBoundary A B (P i)) (i j : ι) :
    rawMatrixHomotopy A B (boundaryHomotopyCocycle A B hA hc P hP i j) = P j - P i :=
  (Classical.choose_spec ((rawMatrixBoundary_kernel_eq_unique_homotopy A B hA hc
    (P j - P i)).mp (by rw [map_sub, hP i j, sub_self]))).1

/-- Triple-overlap compatibility follows from uniqueness, without chosen invariant splittings. -/
theorem boundaryHomotopyCocycle_add [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0)
    (hc : IsRelPrime A.det B.det) (P : ι → Matrix I J R × Matrix I J R)
    (hP : ∀ i j, rawMatrixBoundary A B (P j) = rawMatrixBoundary A B (P i)) (i j k : ι) :
    boundaryHomotopyCocycle A B hA hc P hP i j +
      boundaryHomotopyCocycle A B hA hc P hP j k =
        boundaryHomotopyCocycle A B hA hc P hP i k := by
  apply rawMatrixHomotopy_injective A B hA
  rw [map_add, boundaryHomotopyCocycle_spec, boundaryHomotopyCocycle_spec,
    boundaryHomotopyCocycle_spec]
  abel

end Matrix
