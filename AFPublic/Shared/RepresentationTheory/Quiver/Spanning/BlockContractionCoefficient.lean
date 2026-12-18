/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DeterminantCoefficient
import Mathlib.Tactic

/-!
# The exact coefficient for source and target blocks

## Main declarations

* `coeff_det_taggedMatrixSum_block`
* `blockAlternatingContraction`
* `coeff_det_supportedStrandMatrices`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {S I J R : Type*} [Fintype S] [DecidableEq S] [CommRing R]

/-- Permutations of strand labels that preserve a specified block label. -/
def fiberPreservingPerms (f : S → I) : Finset (Equiv.Perm S) := by
  classical
  exact Finset.univ.filter (fun σ ↦ ∀ s, f (σ s) = f s)

/-- Alternate source and target legs independently within their own determinant blocks. -/
def blockAlternatingContraction (source : S → I) (target : S → J)
    (A : S → Matrix S S R) : R :=
  ∑ σ ∈ fiberPreservingPerms source, ∑ τ ∈ fiberPreservingPerms target,
    (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
      ∏ s, A s (τ s) (σ s)

/-- A family supported in its designated source/target block needs only block-preserving
permutations in its double alternating contraction. -/
theorem alternatingMatrixContraction_eq_block
    (source : S → I) (target : S → J) (A : S → Matrix S S R)
    (hA : ∀ s r c, target r ≠ target s ∨ source c ≠ source s → A s r c = 0) :
    alternatingMatrixContraction A = blockAlternatingContraction source target A := by
  classical
  unfold alternatingMatrixContraction blockAlternatingContraction
  simp only [fiberPreservingPerms, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : ∀ s, source (σ s) = source s
  · rw [ite_eq_left hσ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : ∀ s, target (τ s) = target s
    · rw [ite_eq_left hτ]
    · rw [ite_eq_right hτ]
      obtain ⟨s, hs⟩ := not_forall.mp hτ
      have hp : (∏ t, A t (τ t) (σ t)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        exact hA s (τ s) (σ s) (Or.inl hs)
      rw [hp, mul_zero]
  · rw [ite_eq_right hσ]
    obtain ⟨s, hs⟩ := not_forall.mp hσ
    apply Finset.sum_eq_zero
    intro τ _
    have hp : (∏ t, A t (τ t) (σ t)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      exact hA s (τ s) (σ s) (Or.inr hs)
    rw [hp, mul_zero]

/-- The exact A4 block coefficient identity, in intrinsic fiber-permutation coordinates.
The same strand set indexes both rows and columns, so no additional matching sign occurs. -/
theorem coeff_det_taggedMatrixSum_block
    (source : S → I) (target : S → J) (A : S → Matrix S S R)
    (hA : ∀ s r c, target r ≠ target s ∨ source c ≠ source s → A s r c = 0) :
    (Matrix.det (taggedMatrixSum A)).coeff (squarefreeExponent S) =
      blockAlternatingContraction source target A := by
  rw [coeff_det_taggedMatrixSum, alternatingMatrixContraction_eq_block source target A hA]

/-- Embed each strand matrix into its specified source and target block. -/
def supportedStrandMatrices (source : S → I) (target : S → J)
    (P : S → Matrix S S R) : S → Matrix S S R := by
  classical
  exact fun s r c ↦ if target r = target s ∧ source c = source s then P s r c else 0

omit [Fintype S] [DecidableEq S] in
/-- Block embedding satisfies the support condition of the exact coefficient identity. -/
theorem supportedStrandMatrices_support (source : S → I) (target : S → J)
    (P : S → Matrix S S R) (s r c : S)
    (h : target r ≠ target s ∨ source c ≠ source s) :
    supportedStrandMatrices source target P s r c = 0 := by
  classical
  simp only [supportedStrandMatrices]
  rw [ite_eq_right]
  exact fun hh ↦ h.elim (fun hn ↦ hn hh.1) (fun hn ↦ hn hh.2)

/-- An application-ready coefficient formula for arbitrary strand matrices and block maps. -/
theorem coeff_det_supportedStrandMatrices (source : S → I) (target : S → J)
    (P : S → Matrix S S R) :
    (Matrix.det (taggedMatrixSum (supportedStrandMatrices source target P))).coeff
        (squarefreeExponent S) =
      blockAlternatingContraction source target (supportedStrandMatrices source target P) := by
  exact coeff_det_taggedMatrixSum_block source target _
    (supportedStrandMatrices_support source target P)

end Quiver.RepSpace.Spanning
