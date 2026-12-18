/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorFFT
import Mathlib.Tactic

/-!
# Invariance of the classical mixed contractions

## Main declarations

* `mixedPullback_pairing`, `mixedPullback_vectorDet`, `mixedPullback_covectorDet`:
  the three generators are invariant under SL.
* `mixedContractionSpan_le`: every multilinear contraction lies in the multilinear
  invariant space.
* `mixedTensorFFTInput_iff_spanning`: the external FFT input is needed only for the
  forward spanning inclusion; its converse is proved here.

Source: Weyl, *The classical groups*; SVdB arXiv:math/9907174v1,
Section 2, pp. 4--5, before Theorem 2.1 (worksheet A3).
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k : Type*} [Field k] {n p q : ℕ}

private def vectorColumn (v : Fin p) :
    Matrix (Fin n) Unit (MvPolynomial (MixedVar n p q) k) := fun r _ ↦ X (Sum.inl v, r)

private def covectorRow (c : Fin q) :
    Matrix Unit (Fin n) (MvPolynomial (MixedVar n p q) k) := fun _ r ↦ X (Sum.inr c, r)

private theorem map_vectorColumn (U : Matrix.SpecialLinearGroup (Fin n) k) (v : Fin p) :
    (vectorColumn v).map (mixedPullback (p := p) (q := q) U) =
      (U : Matrix (Fin n) (Fin n) k).map C * vectorColumn v := by
  ext r s
  simp [vectorColumn, mixedPullback, Matrix.mul_apply]

private theorem map_covectorRow (U : Matrix.SpecialLinearGroup (Fin n) k) (c : Fin q) :
    (covectorRow c).map (mixedPullback (p := p) (q := q) U) =
      covectorRow c * ((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k).map C := by
  ext r s
  simp [covectorRow, mixedPullback, Matrix.mul_apply, mul_comm]

/-- The pairing is fixed because the two matrix actions cancel. -/
@[simp] theorem mixedPullback_pairing (U : Matrix.SpecialLinearGroup (Fin n) k)
    (v : Fin p) (c : Fin q) : mixedPullback U (mixedPairing v c) = mixedPairing v c := by
  have hU : ((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) *
      (U : Matrix (Fin n) (Fin n) k) = 1 := by
    change ((U⁻¹ * U : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      ((1 : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)
    rw [inv_mul_cancel]
  have hinv : (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
      Matrix (Fin n) (Fin n) k).map (C : k →+* MvPolynomial (MixedVar n p q) k)) *
      (U : Matrix (Fin n) (Fin n) k).map C = 1 := by
    rw [← Matrix.map_mul, hU]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hm : ((covectorRow c * vectorColumn v).map (mixedPullback U)) =
      covectorRow (n := n) (k := k) c * vectorColumn v := by
    rw [Matrix.map_mul, map_covectorRow, map_vectorColumn]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc
      (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k).map C), hinv, Matrix.one_mul]
  have he := congrArg (fun M : Matrix Unit Unit (MvPolynomial (MixedVar n p q) k) ↦
    M () ()) hm
  simpa only [Matrix.map_apply, Matrix.mul_apply, covectorRow, vectorColumn,
    mixedPairing, mul_comm] using he

/-- A vector bracket transforms by the determinant of the gauge, which is one. -/
@[simp] theorem mixedPullback_vectorDet (U : Matrix.SpecialLinearGroup (Fin n) k)
    (v : Fin n → Fin p) : mixedPullback U (mixedVectorDet (q := q) v) = mixedVectorDet v := by
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (MixedVar n p q) k) :=
    fun r c ↦ X (Sum.inl (v c), r)
  have hm : V.map (mixedPullback U) = (U : Matrix (Fin n) (Fin n) k).map C * V := by
    funext r c
    change mixedPullback U (X (Sum.inl (v c), r)) =
      ∑ s, C ((U : Matrix (Fin n) (Fin n) k) r s) * X (Sum.inl (v c), s)
    simp only [mixedPullback, aeval_X]
  have hd : ((U : Matrix (Fin n) (Fin n) k).map
      (C : k →+* MvPolynomial (MixedVar n p q) k)).det = 1 :=
    (RingHom.map_det C _).symm.trans (by simp)
  change mixedPullback U V.det = V.det
  exact ((mixedPullback U).map_det V).trans
    ((congrArg Matrix.det hm).trans (by rw [Matrix.det_mul, hd, one_mul]))

/-- A covector bracket transforms by the inverse determinant, also one. -/
@[simp] theorem mixedPullback_covectorDet (U : Matrix.SpecialLinearGroup (Fin n) k)
    (c : Fin n → Fin q) : mixedPullback U (mixedCovectorDet (p := p) c) =
      mixedCovectorDet c := by
  let Cmat : Matrix (Fin n) (Fin n) (MvPolynomial (MixedVar n p q) k) :=
    fun r s ↦ X (Sum.inr (c r), s)
  have hm : Cmat.map (mixedPullback U) =
      Cmat * ((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k).map C := by
    funext r s
    change mixedPullback U (X (Sum.inr (c r), s)) =
      ∑ t, X (Sum.inr (c r), t) *
        C (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) t s)
    simp only [mixedPullback, aeval_X]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hd : (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
      Matrix (Fin n) (Fin n) k).map (C : k →+* MvPolynomial (MixedVar n p q) k)).det = 1 :=
    (RingHom.map_det C _).symm.trans <| (congrArg C
      (Matrix.SpecialLinearGroup.det_coe (U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k))).trans
        (map_one C)
  change mixedPullback U Cmat.det = Cmat.det
  exact ((mixedPullback U).map_det Cmat).trans
    ((congrArg Matrix.det hm).trans (by rw [Matrix.det_mul, hd, mul_one]))

/-- Every finite product of contractions is an invariant polynomial. -/
theorem mixedContractionPolynomial_mem (D : MixedContraction n p q) :
    mixedContractionPolynomial (k := k) D ∈ mixedInvariantSpace n p q := by
  intro U
  simp [mixedContractionPolynomial, map_list_prod, List.map_map, Function.comp_def]

/-- The easy FFT inclusion, including its multilinear grading, is unconditional. -/
theorem mixedContractionSpan_le :
    mixedContractionSpan (k := k) n p q ≤ mixedInvariantSpace n p q ⊓
      weightedHomogeneousSubmodule k mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q)) := by
  apply Submodule.span_le.mpr
  rintro f ⟨D, rfl, hd⟩
  exact ⟨mixedContractionPolynomial_mem D, hd⟩

/-- Only the forward inclusion needs classical invariant theory. -/
theorem mixedTensorFFTInput_iff_spanning : MixedTensorFFTInput k ↔
    ∀ n : ℕ, 0 < n → ∀ p q : ℕ,
      mixedInvariantSpace (k := k) n p q ⊓
        weightedHomogeneousSubmodule k mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q)) ≤
          mixedContractionSpan (k := k) n p q := by
  exact ⟨fun h n hn p q ↦ (h n hn p q).le,
    fun h n hn p q ↦ le_antisymm (h n hn p q) mixedContractionSpan_le⟩

end Quiver.RepSpace.Spanning
