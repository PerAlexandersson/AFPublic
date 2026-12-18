/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorFFT
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedContractions

/-!
# Determinant characters of the actual mixed contraction polynomials

## Main declarations

* `mixedGLPullback_pairing`
* `mixedGLPullback_vectorDet`
* `mixedGLPullback_covectorDet`
* `mixedGLPullback_contraction`

Worksheet A3, issue144-7597811277.md and issue144-7599861785.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
Related tensor regrouping: upstream Tau Ceti d91980bd,
`TauCeti/LinearAlgebra/PiTensorProduct/Sigma.lean`. No source is vendored here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k : Type*} [Field k] {n p q : ℕ}

/-- The full GL substitution, extending the frozen SL vector and covector conventions. -/
def mixedGLPullback (U : Matrix.GeneralLinearGroup (Fin n) k) :
    MvPolynomial (MixedVar n p q) k →ₐ[k] MvPolynomial (MixedVar n p q) k :=
  aeval fun x ↦ match x.1 with
    | Sum.inl v => ∑ s, C (U.val x.2 s) * X (Sum.inl v, s)
    | Sum.inr c => ∑ s, C ((U⁻¹).val s x.2) * X (Sum.inr c, s)

/-- Pairings are fixed under the full general linear group. -/
theorem mixedGLPullback_pairing (U : Matrix.GeneralLinearGroup (Fin n) k)
    (v : Fin p) (c : Fin q) : mixedGLPullback U (mixedPairing v c) = mixedPairing v c := by
  let V : Matrix (Fin n) Unit (MvPolynomial (MixedVar n p q) k) := fun r _ ↦ X (Sum.inl v, r)
  let W : Matrix Unit (Fin n) (MvPolynomial (MixedVar n p q) k) := fun _ r ↦ X (Sum.inr c, r)
  have hV : V.map (mixedGLPullback U) = U.val.map C * V := by
    funext r s
    change mixedGLPullback U (X (Sum.inl v, r)) =
      ∑ t, C (U.val r t) * X (Sum.inl v, t)
    simp only [mixedGLPullback, aeval_X]
  have hW : W.map (mixedGLPullback U) = W * (U⁻¹).val.map C := by
    funext r s
    change mixedGLPullback U (X (Sum.inr c, s)) =
      ∑ t, X (Sum.inr c, t) * C ((U⁻¹).val t s)
    simp only [mixedGLPullback, aeval_X]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hU : (U⁻¹).val * U.val = 1 := congrArg Units.val (inv_mul_cancel U)
  have hC : (U⁻¹).val.map (C : k →+* MvPolynomial (MixedVar n p q) k) * U.val.map C = 1 := by
    rw [← Matrix.map_mul, hU]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have he : (W * V).map (mixedGLPullback U) = W * V := by
    rw [Matrix.map_mul, hV, hW, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((U⁻¹).val.map (C : k →+* MvPolynomial (MixedVar n p q) k)),
      hC, Matrix.one_mul]
  have hh := congrArg (fun M : Matrix Unit Unit (MvPolynomial (MixedVar n p q) k) ↦ M () ()) he
  change mixedGLPullback U (∑ r, X (Sum.inr c, r) * X (Sum.inl v, r)) =
    ∑ r, X (Sum.inr c, r) * X (Sum.inl v, r) at hh
  simpa only [mixedPairing, mul_comm] using hh

/-- A vector bracket has the determinant character, with its frozen column order. -/
theorem mixedGLPullback_vectorDet (U : Matrix.GeneralLinearGroup (Fin n) k)
    (v : Fin n → Fin p) : mixedGLPullback U (mixedVectorDet (q := q) v) =
      C U.val.det * mixedVectorDet v := by
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (MixedVar n p q) k) :=
    fun r c ↦ X (Sum.inl (v c), r)
  have hm : V.map (mixedGLPullback U) = U.val.map C * V := by
    funext r c
    change mixedGLPullback U (X (Sum.inl (v c), r)) =
      ∑ t, C (U.val r t) * X (Sum.inl (v c), t)
    simp only [mixedGLPullback, aeval_X]
  change mixedGLPullback U (Matrix.det V) = C U.val.det * Matrix.det V
  calc
    _ = Matrix.det (V.map (mixedGLPullback U)) := (mixedGLPullback U).map_det V
    _ = Matrix.det (U.val.map C * V) := congrArg Matrix.det hm
    _ = _ := by
      have hd : Matrix.det (U.val.map (C : k →+* MvPolynomial (MixedVar n p q) k)) =
          C U.val.det := (RingHom.map_det C _).symm
      rw [Matrix.det_mul, hd]

/-- A covector bracket has the inverse determinant character, with its frozen row order. -/
theorem mixedGLPullback_covectorDet (U : Matrix.GeneralLinearGroup (Fin n) k)
    (v : Fin n → Fin q) : mixedGLPullback U (mixedCovectorDet (p := p) v) =
      C (U⁻¹).val.det * mixedCovectorDet v := by
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (MixedVar n p q) k) :=
    fun r c ↦ X (Sum.inr (v r), c)
  have hm : V.map (mixedGLPullback U) = V * (U⁻¹).val.map C := by
    funext r c
    change mixedGLPullback U (X (Sum.inr (v r), c)) =
      ∑ t, X (Sum.inr (v r), t) * C ((U⁻¹).val t c)
    simp only [mixedGLPullback, aeval_X]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change mixedGLPullback U (Matrix.det V) = C (U⁻¹).val.det * Matrix.det V
  calc
    _ = Matrix.det (V.map (mixedGLPullback U)) := (mixedGLPullback U).map_det V
    _ = Matrix.det (V * (U⁻¹).val.map C) := congrArg Matrix.det hm
    _ = _ := by
      have hd : Matrix.det ((U⁻¹).val.map (C : k →+* MvPolynomial (MixedVar n p q) k)) =
          C (U⁻¹).val.det := (RingHom.map_det C _).symm
      rw [Matrix.det_mul, hd, mul_comm]

/-- Vector blocks contribute +1 and covector blocks -1 to the determinant exponent. -/
def mixedContractionCharacter (D : MixedContraction n p q) : ℤ :=
  (D.vectors.length : ℤ) - D.covectors.length

private theorem prod_map_C_mul {S : Type*} (L : List S)
    (c : k) (f : S → MvPolynomial (MixedVar n p q) k) :
    (L.map (fun x ↦ C c * f x)).prod = C (c ^ L.length) * (L.map f).prod := by
  rw [List.prod_map_mul]
  simp

/-- Every mixed contraction is an actual GL semi-invariant of its block-count character. -/
theorem mixedGLPullback_contraction (U : Matrix.GeneralLinearGroup (Fin n) k)
    (D : MixedContraction n p q) :
    mixedGLPullback U (mixedContractionPolynomial D) =
      C (((Matrix.GeneralLinearGroup.det U) ^ mixedContractionCharacter D : kˣ) : k) *
        mixedContractionPolynomial D := by
  have he : ((Matrix.GeneralLinearGroup.det U) ^ mixedContractionCharacter D : kˣ) =
      Matrix.GeneralLinearGroup.det U ^ D.vectors.length *
        Matrix.GeneralLinearGroup.det (U⁻¹) ^ D.covectors.length := by
    simp only [mixedContractionCharacter, zpow_sub, zpow_natCast, map_inv, inv_pow]
  rw [he]
  simp only [mixedContractionPolynomial, map_mul, map_list_prod, List.map_map,
    Function.comp_def, mixedGLPullback_pairing, mixedGLPullback_vectorDet,
    mixedGLPullback_covectorDet, prod_map_C_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Matrix.GeneralLinearGroup.val_det_apply, map_mul]
  ring

end Quiver.RepSpace.Spanning
