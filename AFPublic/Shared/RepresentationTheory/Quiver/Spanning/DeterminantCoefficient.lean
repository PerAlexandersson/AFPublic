/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PolarizationCoefficients
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The exact squarefree determinant coefficient

## Main declarations

* `coeff_squarefree_prod_linear`
* `coeff_det_taggedMatrixSum`
* `alternatingMatrixContraction`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {S : Type*} [Fintype S]

/-- The occurrence degree of the values of a finite self-map. -/
def functionOccurrence (f : S → S) : S →₀ ℕ := ∑ s, Finsupp.single (f s) 1

/-- A finite self-map uses every label once exactly when it is a permutation. -/
theorem functionOccurrence_eq_squarefree_iff (f : S → S) :
    functionOccurrence f = squarefreeExponent S ↔ Function.Bijective f := by
  classical
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · have hs : Function.Surjective f := by
      intro s
      by_contra hn
      have hf (t : S) : f t ≠ s := fun ht ↦ hn ⟨t, ht⟩
      have he := congrArg (fun δ : S →₀ ℕ ↦ δ s) h
      simp only [functionOccurrence, Finsupp.finsetSum_apply, squarefreeExponent_apply] at he
      have hz : (∑ t, Finsupp.single (f t) 1 s) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ Finsupp.single_eq_of_ne (hf t).symm
      exact Nat.zero_ne_one (hz.symm.trans he)
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · let e := Equiv.ofBijective f hf
    change (∑ s, Finsupp.single (e s) 1) = _
    have he : (∑ s, Finsupp.single (e s) 1) = ∑ s : S, Finsupp.single s 1 :=
      Equiv.sum_comp e (fun s : S ↦ Finsupp.single s 1)
    rw [he]
    ext s
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [DecidableEq S]

section Semiring

variable {R : Type*} [CommSemiring R]

/-- The squarefree coefficient of a product of linear forms is a sum over permutations. -/
theorem coeff_squarefree_prod_linear (B : S → S → R) :
    (∏ c, ∑ s, monomial (Finsupp.single s 1) (B c s) : MvPolynomial S R).coeff
        (squarefreeExponent S) =
      ∑ σ : Equiv.Perm S, ∏ c, B c (σ c) := by
  classical
  rw [Fintype.prod_sum]
  simp_rw [← monomial_sum_prod]
  simp only [coeff_sum, coeff_monomial]
  change (∑ f : S → S, if functionOccurrence f = squarefreeExponent S then
    ∏ i, B i (f i) else 0) = _
  simp_rw [functionOccurrence_eq_squarefree_iff]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (f : S → S) hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
  · exact fun f hf ↦ Finset.mem_univ _
  · exact fun f hf g hg hfg ↦ congrArg Equiv.toFun hfg
  · refine fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, ?_⟩
    exact Equiv.ext fun _ ↦ rfl
  · exact fun f hf ↦ rfl

end Semiring

variable {R : Type*} [CommRing R]

/-- Add one independently tagged matrix for each strand. Rows and columns share its label set. -/
def taggedMatrixSum (A : S → Matrix S S R) : Matrix S S (MvPolynomial S R) :=
  fun r c ↦ ∑ s, monomial (Finsupp.single s 1) (A s r c)

/-- The unnormalized contraction: independently alternate the source and target legs. -/
def alternatingMatrixContraction (A : S → Matrix S S R) : R :=
  ∑ σ : Equiv.Perm S, ∑ τ : Equiv.Perm S,
    (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
      ∏ s, A s (τ s) (σ s)

/-- Leibniz expansion followed by squarefree extraction. -/
theorem coeff_det_taggedMatrixSum_expansion (A : S → Matrix S S R) :
    (Matrix.det (taggedMatrixSum A)).coeff (squarefreeExponent S) =
      ∑ ρ : Equiv.Perm S, ∑ η : Equiv.Perm S,
        ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ c, A (η c) (ρ c) c := by
  classical
  rw [Matrix.det_apply', coeff_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hc : (((Equiv.Perm.sign ρ : ℤ) : MvPolynomial S R)) =
      C (((Equiv.Perm.sign ρ : ℤ) : R)) :=
    (map_intCast (C : R →+* MvPolynomial S R) _).symm
  simp only [taggedMatrixSum]
  rw [hc, coeff_C_mul, coeff_squarefree_prod_linear, Finset.mul_sum]

/-- The exact squarefree determinant coefficient is its double alternating contraction.
No division or factorial occurs, and the coefficient ring may have zero divisors. -/
theorem coeff_det_taggedMatrixSum (A : S → Matrix S S R) :
    (Matrix.det (taggedMatrixSum A)).coeff (squarefreeExponent S) =
      alternatingMatrixContraction A := by
  classical
  rw [coeff_det_taggedMatrixSum_expansion, Finset.sum_comm]
  let F (η : Equiv.Perm S) : R := ∑ ρ : Equiv.Perm S,
    ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ c, A (η c) (ρ c) c
  change (∑ η, F η) = _
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm S)) F]
  change (∑ σ : Equiv.Perm S, ∑ ρ : Equiv.Perm S,
    ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ c, A (σ.symm c) (ρ c) c) = _
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let G (ρ : Equiv.Perm S) : R :=
    ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ c, A (σ.symm c) (ρ c) c
  change (∑ ρ, G ρ) = _
  rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹) G]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hp : (∏ c, A (σ.symm c) ((τ * σ⁻¹) c) c) = ∏ s, A s (τ s) (σ s) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] using (Equiv.prod_comp σ (fun c ↦ A (σ.symm c) ((τ * σ⁻¹) c) c)).symm
  change ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : R) *
    (∏ c, A (σ.symm c) ((τ * σ⁻¹) c) c) = _
  rw [hp]
  simp only [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  ring

end Quiver.RepSpace.Spanning
