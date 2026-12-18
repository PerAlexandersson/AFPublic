/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Exact gauge identities for embedded coordinate blocks

## Main declarations

* `sigmaBlockEmbed_gauge`
* `coordinateBlockGauge_mul_embed`
* `coordinateBlockGauge_map_det`

Worksheet A5, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {R : Type*} [CommRing R]

/-- Embed a rectangular matrix in one prescribed source/target coordinate block. -/
def sigmaBlockEmbed {I J : Type*} (n : I → ℕ) (m : J → ℕ) (i : I) (j : J)
    (P : Matrix (Fin (m j)) (Fin (n i)) R) :
    Matrix (Σ b, Fin (m b)) (Σ b, Fin (n b)) R := by
  classical
  exact fun r c ↦ if ht : r.1 = j then if hs : c.1 = i then
    P (Fin.cast (congrArg m ht) r.2) (Fin.cast (congrArg n hs) c.2) else 0 else 0

/-- Left multiplication by a dependent block diagonal matrix only sums in the row block. -/
theorem blockDiagonal_mul_apply {I C : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (M : Matrix (Σ i, Fin (n i)) C R)
    (i : I) (r : Fin (n i)) (c : C) :
    (Matrix.blockDiagonal' A * M) ⟨i, r⟩ c = ∑ u, A i r u * M ⟨i, u⟩ c := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Right multiplication by a dependent block diagonal matrix only sums in the column block. -/
theorem mul_blockDiagonal_apply {I C : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (M : Matrix C (Σ i, Fin (n i)) R)
    (r : C) (i : I) (c : Fin (n i)) :
    (M * Matrix.blockDiagonal' A) r ⟨i, c⟩ = ∑ u, M r ⟨i, u⟩ * A i u c := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Block-diagonal changes of bases act on an embedded matrix in its two literal blocks. -/
theorem sigmaBlockEmbed_gauge {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (n : I → ℕ) (m : J → ℕ) (i : I) (j : J)
    (P : Matrix (Fin (m j)) (Fin (n i)) R)
    (S : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R)
    (T : ∀ j, Matrix (Fin (m j)) (Fin (m j)) R) :
    Matrix.blockDiagonal' T * sigmaBlockEmbed n m i j P * Matrix.blockDiagonal' S =
      sigmaBlockEmbed n m i j (T j * P * S i) := by
  funext r c
  rcases r with ⟨j', r⟩
  rcases c with ⟨i', c⟩
  rw [mul_blockDiagonal_apply]
  simp_rw [blockDiagonal_mul_apply]
  by_cases hj : j' = j
  · subst j'
    by_cases hi : i' = i
    · subst i'
      simp only [sigmaBlockEmbed, dite_eq_left, Fin.cast_refl, id_eq, Matrix.mul_apply]
    · simp [sigmaBlockEmbed, hi]
  · simp [sigmaBlockEmbed, hj]

/-- Coefficient substitution commutes with the literal rectangular block embedding. -/
theorem sigmaBlockEmbed_map {R' I J : Type*} [CommRing R'] (f : R →+* R')
    (n : I → ℕ) (m : J → ℕ) (i : I) (j : J)
    (P : Matrix (Fin (m j)) (Fin (n i)) R) :
    (sigmaBlockEmbed n m i j P).map f = sigmaBlockEmbed n m i j (P.map f) := by
  classical
  funext r c
  dsimp only [sigmaBlockEmbed, Matrix.map_apply]
  split_ifs <;> simp only [map_zero]

/-- Transport a block diagonal matrix to an arbitrary total coordinate index set. -/
def coordinateBlockGauge {S I : Type*} (n : I → ℕ) [DecidableEq I]
    (e : S ≃ Σ i, Fin (n i)) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) : Matrix S S R :=
  (Matrix.blockDiagonal' A).submatrix e e

/-- Reindexing the two coordinate spaces preserves the exact embedded gauge identity. -/
theorem coordinateBlockGauge_mul_embed {S I J : Type*} [Fintype S] [Finite I] [Finite J]
    [DecidableEq I] [DecidableEq J] (n : I → ℕ) (m : J → ℕ)
    (eS : S ≃ Σ i, Fin (n i)) (eT : S ≃ Σ j, Fin (m j)) (i : I) (j : J)
    (P : Matrix (Fin (m j)) (Fin (n i)) R)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R)
    (B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) R) :
    coordinateBlockGauge m eT B * (sigmaBlockEmbed n m i j P).submatrix eT eS *
      coordinateBlockGauge n eS A =
        (sigmaBlockEmbed n m i j (B j * P * A i)).submatrix eT eS := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  unfold coordinateBlockGauge
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, sigmaBlockEmbed_gauge]

/-- The determinant of the transported coordinate gauge is the exact product of block determinants.
Reuses upstream Tau Ceti d91980bd, `TauCeti/LinearAlgebra/Matrix/Block.lean`. -/
theorem coordinateBlockGauge_det {S I : Type*} [Fintype S] [DecidableEq S]
    [Fintype I] [DecidableEq I] (n : I → ℕ) (e : S ≃ Σ i, Fin (n i))
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    Matrix.det (coordinateBlockGauge n e A) = ∏ i, Matrix.det (A i) := by
  unfold coordinateBlockGauge
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal']

/-- Coefficient substitution preserves the exact product formula
for coordinate-gauge determinants. -/
theorem coordinateBlockGauge_map_det {R' S I : Type*} [CommRing R']
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (f : R →+* R') (n : I → ℕ) (e : S ≃ Σ i, Fin (n i))
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    Matrix.det (coordinateBlockGauge n e (fun i ↦ (A i).map f)) =
      f (∏ i, Matrix.det (A i)) := by
  rw [coordinateBlockGauge_det, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (RingHom.map_det f (A i)).symm

end Quiver.RepSpace.Spanning
