/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedGLContractions
import Mathlib.Tactic

/-!
# Occurrence degrees of multilinear mixed contractions

## Main declarations

* `mixedContractionPolynomial_isWeightedHomogeneous_degree`
* `mixedContractionDegree_eq_squarefree`
* `mixedContractionCharacter_degree_balance`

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

/-- The occurrence degree of one pairing. -/
def mixedPairingDegree (v : Fin p) (c : Fin q) : (Fin p ⊕ Fin q) →₀ ℕ :=
  Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inr c) 1

/-- The occurrence degree of one vector bracket, retaining repeated legs. -/
def mixedVectorDegree (v : Fin n → Fin p) : (Fin p ⊕ Fin q) →₀ ℕ :=
  ∑ r, Finsupp.single (Sum.inl (v r)) 1

/-- The occurrence degree of one covector bracket, retaining repeated legs. -/
def mixedCovectorDegree (v : Fin n → Fin q) : (Fin p ⊕ Fin q) →₀ ℕ :=
  ∑ r, Finsupp.single (Sum.inr (v r)) 1

/-- Count every occurrence in the actual lists of the frozen contraction interface. -/
def mixedContractionDegree (D : MixedContraction n p q) : (Fin p ⊕ Fin q) →₀ ℕ :=
  (D.pairings.map (fun x ↦ mixedPairingDegree x.1 x.2)).sum +
    (D.vectors.map mixedVectorDegree).sum + (D.covectors.map mixedCovectorDegree).sum

/-- A determinant whose columns are homogeneous has the sum of their degrees. -/
theorem det_isWeightedHomogeneous_columns {S M : Type*} [AddCommMonoid M]
    (w : S → M) (δ : Fin n → M) (A : Matrix (Fin n) (Fin n) (MvPolynomial S k))
    (hA : ∀ r c, (A r c).IsWeightedHomogeneous w (δ c)) :
    (Matrix.det A).IsWeightedHomogeneous w (∑ c, δ c) := by
  rw [Matrix.det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun i ↦ A (σ i) i) δ
    (fun i _ ↦ hA (σ i) i)
  have hc : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial S k)) =
      C (((Equiv.Perm.sign σ : ℤ) : k)) := (map_intCast (C : k →+* MvPolynomial S k) _).symm
  rw [hc]
  exact hp.C_mul _

/-- The pairing is homogeneous of its two actual slot occurrences. -/
theorem mixedPairing_isWeightedHomogeneous_degree (v : Fin p) (c : Fin q) :
    (mixedPairing (n := n) (k := k) v c).IsWeightedHomogeneous mixedSlotWeight
      (mixedPairingDegree v c) := by
  exact IsWeightedHomogeneous.sum _ _ _ fun r _ ↦
    (isWeightedHomogeneous_X k mixedSlotWeight (Sum.inl v, r)).mul
      (isWeightedHomogeneous_X k mixedSlotWeight (Sum.inr c, r))

/-- A vector bracket has its full occurrence degree, even when it vanishes. -/
theorem mixedVectorDet_isWeightedHomogeneous_degree (v : Fin n → Fin p) :
    (mixedVectorDet (q := q) (k := k) v).IsWeightedHomogeneous mixedSlotWeight
      (mixedVectorDegree v) := by
  exact det_isWeightedHomogeneous_columns _ _ _ fun r c ↦
    isWeightedHomogeneous_X k mixedSlotWeight (Sum.inl (v c), r)

/-- A covector bracket has its full occurrence degree, using its frozen row order. -/
theorem mixedCovectorDet_isWeightedHomogeneous_degree (v : Fin n → Fin q) :
    (mixedCovectorDet (p := p) (k := k) v).IsWeightedHomogeneous mixedSlotWeight
      (mixedCovectorDegree v) := by
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (MixedVar n p q) k) :=
    fun r c ↦ X (Sum.inr (v r), c)
  have he : Matrix.det A.transpose = mixedCovectorDet (k := k) (p := p) v :=
    Matrix.det_transpose A
  rw [← he]
  exact det_isWeightedHomogeneous_columns _ _ _ fun r c ↦
    isWeightedHomogeneous_X k mixedSlotWeight (Sum.inr (v c), r)

private theorem homogeneous_list_prod {S M T : Type*} [AddCommMonoid M]
    (w : S → M) (L : List T) (F : T → MvPolynomial S k) (δ : T → M)
    (h : ∀ t, (F t).IsWeightedHomogeneous w (δ t)) :
    (L.map F).prod.IsWeightedHomogeneous w (L.map δ).sum := by
  induction L with
  | nil => exact isWeightedHomogeneous_one k w
  | cons x L hL => exact (h x).mul hL

/-- Every frozen contraction polynomial is homogeneous of its actual occurrence count. -/
theorem mixedContractionPolynomial_isWeightedHomogeneous_degree (D : MixedContraction n p q) :
    (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (mixedContractionDegree D) := by
  exact ((homogeneous_list_prod mixedSlotWeight D.pairings _ _
      (fun x ↦ mixedPairing_isWeightedHomogeneous_degree x.1 x.2)).mul
    (homogeneous_list_prod mixedSlotWeight D.vectors _ _
      mixedVectorDet_isWeightedHomogeneous_degree)).mul
    (homogeneous_list_prod mixedSlotWeight D.covectors _ _
      mixedCovectorDet_isWeightedHomogeneous_degree)

/-- Nonzero multilinear generators use each slot exactly once; zero generators are excluded. -/
theorem mixedContractionDegree_eq_squarefree (D : MixedContraction n p q)
    (hD : mixedContractionPolynomial (k := k) D ≠ 0)
    (hdeg : (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q))) :
    mixedContractionDegree D = squarefreeExponent (Fin p ⊕ Fin q) :=
  IsWeightedHomogeneous.inj_right hD
    (mixedContractionPolynomial_isWeightedHomogeneous_degree D) hdeg

/-- Add all vector-slot degrees. -/
def mixedVectorTotal (p q : ℕ) : ((Fin p ⊕ Fin q) →₀ ℕ) →+ ℕ where
  toFun δ := ∑ v, δ (Sum.inl v)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Add all covector-slot degrees. -/
def mixedCovectorTotal (p q : ℕ) : ((Fin p ⊕ Fin q) →₀ ℕ) →+ ℕ where
  toFun δ := ∑ c, δ (Sum.inr c)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

@[simp] theorem mixedVectorTotal_single_left (v : Fin p) :
    mixedVectorTotal p q (Finsupp.single (Sum.inl v) 1) = 1 := by
  simp [mixedVectorTotal, Finsupp.single_apply]

@[simp] theorem mixedVectorTotal_single_right (c : Fin q) :
    mixedVectorTotal p q (Finsupp.single (Sum.inr c) 1) = 0 := by
  simp [mixedVectorTotal]

@[simp] theorem mixedCovectorTotal_single_left (v : Fin p) :
    mixedCovectorTotal p q (Finsupp.single (Sum.inl v) 1) = 0 := by
  simp [mixedCovectorTotal]

@[simp] theorem mixedCovectorTotal_single_right (c : Fin q) :
    mixedCovectorTotal p q (Finsupp.single (Sum.inr c) 1) = 1 := by
  simp [mixedCovectorTotal, Finsupp.single_apply]

@[simp] theorem mixedVectorTotal_pairing (v : Fin p) (c : Fin q) :
    mixedVectorTotal p q (mixedPairingDegree v c) = 1 := by simp [mixedPairingDegree]

@[simp] theorem mixedCovectorTotal_pairing (v : Fin p) (c : Fin q) :
    mixedCovectorTotal p q (mixedPairingDegree v c) = 1 := by simp [mixedPairingDegree]

@[simp] theorem mixedVectorTotal_vector (v : Fin n → Fin p) :
    mixedVectorTotal p q (mixedVectorDegree v) = n := by simp [mixedVectorDegree]

@[simp] theorem mixedVectorTotal_covector (v : Fin n → Fin q) :
    mixedVectorTotal p q (mixedCovectorDegree v) = 0 := by simp [mixedCovectorDegree]

@[simp] theorem mixedCovectorTotal_vector (v : Fin n → Fin p) :
    mixedCovectorTotal p q (mixedVectorDegree v) = 0 := by simp [mixedVectorDegree]

@[simp] theorem mixedCovectorTotal_covector (v : Fin n → Fin q) :
    mixedCovectorTotal p q (mixedCovectorDegree v) = n := by simp [mixedCovectorDegree]

/-- The total vector degree counts pairings and complete vector brackets. -/
theorem mixedVectorTotal_contractionDegree (D : MixedContraction n p q) :
    mixedVectorTotal p q (mixedContractionDegree D) =
      D.pairings.length + n * D.vectors.length := by
  simp [mixedContractionDegree, map_list_sum, List.map_map, Function.comp_def, mul_comm]

/-- The total covector degree counts pairings and complete covector brackets. -/
theorem mixedCovectorTotal_contractionDegree (D : MixedContraction n p q) :
    mixedCovectorTotal p q (mixedContractionDegree D) =
      D.pairings.length + n * D.covectors.length := by
  simp [mixedContractionDegree, map_list_sum, List.map_map, Function.comp_def, mul_comm]

@[simp] theorem mixedVectorTotal_squarefree :
    mixedVectorTotal p q (squarefreeExponent (Fin p ⊕ Fin q)) = p := by
  simp [mixedVectorTotal]

@[simp] theorem mixedCovectorTotal_squarefree :
    mixedCovectorTotal p q (squarefreeExponent (Fin p ⊕ Fin q)) = q := by
  simp [mixedCovectorTotal]

/-- The block-count determinant character is forced by the multilinear arities. -/
theorem mixedContractionCharacter_degree_balance (D : MixedContraction n p q)
    (hD : mixedContractionPolynomial (k := k) D ≠ 0)
    (hdeg : (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q))) :
    (n : ℤ) * mixedContractionCharacter D = (p : ℤ) - q := by
  have hd := mixedContractionDegree_eq_squarefree D hD hdeg
  have hv := congrArg (mixedVectorTotal p q) hd
  have hc := congrArg (mixedCovectorTotal p q) hd
  rw [mixedVectorTotal_contractionDegree, mixedVectorTotal_squarefree] at hv
  rw [mixedCovectorTotal_contractionDegree, mixedCovectorTotal_squarefree] at hc
  have hv' : (D.pairings.length : ℤ) + (n : ℤ) * D.vectors.length = p := by exact_mod_cast hv
  have hc' : (D.pairings.length : ℤ) + (n : ℤ) * D.covectors.length = q := by exact_mod_cast hc
  dsimp only [mixedContractionCharacter]
  linear_combination hv' - hc'

end Quiver.RepSpace.Spanning
