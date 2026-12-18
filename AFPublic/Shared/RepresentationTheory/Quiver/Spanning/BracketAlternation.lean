/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Exact factorization of independent bracket alternations

## Main declarations

* `sum_block_alternations_det`
* `ordered_rankOne_alternation`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {R : Type*} [CommRing R]

/-- Independent finite alternations distribute exactly over their determinant blocks. -/
theorem sum_block_alternations {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (F : ∀ b, Fin (n b) → Fin (n b) → R) :
    (∑ σ : ∀ b, Equiv.Perm (Fin (n b)),
      (∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : R)) * ∏ b, ∏ u, F b u (σ b u)) =
      ∏ b, ∑ σ : Equiv.Perm (Fin (n b)),
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ u, F b u (σ u) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ (Finset.prod_mul_distrib ..).symm

/-- The literal local alternations are determinants, with each leg indexing a column. -/
theorem sum_block_alternations_det {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (F : ∀ b, Fin (n b) → Fin (n b) → R) :
    (∑ σ : ∀ b, Equiv.Perm (Fin (n b)),
      (∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : R)) * ∏ b, ∏ u, F b u (σ b u)) =
      ∏ b, Matrix.det (fun r c ↦ F b c r) := by
  rw [sum_block_alternations]
  exact Finset.prod_congr rfl fun b _ ↦ (Matrix.det_apply' (fun r c : Fin (n b) ↦ F b c r)).symm

/-- A common factor separates from two independent signed alternations. -/
theorem sum_separated_alternations {A B : Type*} [Fintype A] [Fintype B]
    (c : A → R) (d : B → R) (P : R) (V : A → R) (W : B → R) :
    (∑ σ, ∑ τ, (c σ * d τ) * (P * W τ * V σ)) =
      P * (∑ σ, c σ * V σ) * (∑ τ, d τ * W τ) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun τ σ ↦ P * (c σ * V σ) * (d τ * W τ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

/-- An ordered rank-one contraction is the pairing product times the two bracket products.
The two coordinate bijections encode the actual matching, so there is no extra sign. -/
theorem ordered_rankOne_alternation {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (n : I → ℕ) (m : J → ℕ)
    (eS : S ≃ Σ b, Fin (n b)) (eT : S ≃ Σ b, Fin (m b))
    (v : ∀ b, Fin (n b) → Fin (n b) → R)
    (w : ∀ b, Fin (m b) → Fin (m b) → R) (pair : S → R) :
    (∑ σ : ∀ b, Equiv.Perm (Fin (n b)), ∑ τ : ∀ b, Equiv.Perm (Fin (m b)),
      ((∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : R)) *
        (∏ b, ((Equiv.Perm.sign (τ b) : ℤ) : R))) *
      ∏ s, pair s * w (eT s).1 (eT s).2 (τ (eT s).1 (eT s).2) *
        v (eS s).1 (eS s).2 (σ (eS s).1 (eS s).2)) =
      (∏ s, pair s) * (∏ b, Matrix.det (fun r c ↦ v b c r)) *
        (∏ b, Matrix.det (fun r c ↦ w b c r)) := by
  have hv (σ : ∀ b, Equiv.Perm (Fin (n b))) :
      (∏ s, v (eS s).1 (eS s).2 (σ (eS s).1 (eS s).2)) =
        ∏ b, ∏ u, v b u (σ b u) := by
    calc
      _ = ∏ z : Σ b, Fin (n b), v z.1 z.2 (σ z.1 z.2) := Equiv.prod_comp eS _
      _ = _ := Fintype.prod_sigma _
  have hw (τ : ∀ b, Equiv.Perm (Fin (m b))) :
      (∏ s, w (eT s).1 (eT s).2 (τ (eT s).1 (eT s).2)) =
        ∏ b, ∏ u, w b u (τ b u) := by
    calc
      _ = ∏ z : Σ b, Fin (m b), w z.1 z.2 (τ z.1 z.2) := Equiv.prod_comp eT _
      _ = _ := Fintype.prod_sigma _
  simp only [Finset.prod_mul_distrib]
  rw [sum_separated_alternations]
  simp_rw [hv, hw]
  rw [sum_block_alternations_det, sum_block_alternations_det]

end Quiver.RepSpace.Spanning
