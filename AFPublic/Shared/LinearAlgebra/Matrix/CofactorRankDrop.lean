/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank drop detected by signed maximal minors

For a matrix with one more row than column, the signed maximal minors detect column
independence. A common factor in the kernel of a specialization to a field therefore
forces a nonzero vector in the kernel of the specialized matrix.
-/

public section

namespace Matrix

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {n : ℕ}

/-- The columns are independent exactly when some signed maximal minor is nonzero. -/
theorem linearIndependent_cols_iff_exists_signedMaximalMinor_ne_zero
    (M : Matrix (Fin (n + 1)) (Fin n) K) :
    LinearIndependent K M.col ↔ ∃ i, signedMaximalMinor M i ≠ 0 := by
  constructor
  · intro hM
    by_contra hzero
    push Not at hzero
    have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
      rw [← range_mulVecLin]
      apply top_unique
      intro v _
      apply mem_range_of_det_borderColumn_eq_zero M v hM
      rw [det_borderColumn]
      simp only [hzero, mul_zero, Finset.sum_const_zero]
    have hdim := finrank_span_eq_card hM
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
    simp at hdim
  · rintro ⟨i, hi⟩
    have hdet : (M.submatrix i.succAbove id).det ≠ 0 := by
      intro hzero
      exact hi (by simp [signedMaximalMinor, hzero])
    exact LinearIndependent.of_comp (LinearMap.funLeft K K i.succAbove)
      (linearIndependent_cols_of_det_ne_zero hdet)

/-- Signed maximal minors commute with ring homomorphisms. -/
theorem map_signedMaximalMinor (φ : R →+* S) (M : Matrix (Fin (n + 1)) (Fin n) R)
    (i : Fin (n + 1)) :
    φ (signedMaximalMinor M i) = signedMaximalMinor (M.map φ) i := by
  simp only [signedMaximalMinor, map_mul, map_pow, map_neg, map_one, RingHom.map_det_submatrix]

/-- A common factor of all signed maximal minors gives a nonzero kernel vector
after specialization to a field that kills the factor. -/
theorem exists_kernel_of_dvd_signedMaximalMinor (φ : R →+* K)
    (M : Matrix (Fin (n + 1)) (Fin n) R) {f : R} (hf : φ f = 0)
    (h : ∀ i, f ∣ signedMaximalMinor M i) :
    ∃ x : Fin n → K, x ≠ 0 ∧ (M.map φ).mulVec x = 0 := by
  have hdep : ¬ LinearIndependent K (M.map φ).col := by
    intro hind
    obtain ⟨i, hi⟩ := (linearIndependent_cols_iff_exists_signedMaximalMinor_ne_zero _).mp hind
    obtain ⟨r, hr⟩ := h i
    apply hi
    rw [← map_signedMaximalMinor, hr, map_mul, hf, zero_mul]
  by_contra hkernel
  apply hdep
  apply mulVec_injective_iff.mp
  change Function.Injective (M.map φ).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_eq_bot_iff]
  intro x hx
  by_contra hne
  exact hkernel ⟨x, hne, hx⟩

end Matrix
