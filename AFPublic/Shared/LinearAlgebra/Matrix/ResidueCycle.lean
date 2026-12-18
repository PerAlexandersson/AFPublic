/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! # Matrix algebra for extension residues and codimension-two pencils -/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Discriminant of a binary quadratic with coefficients in descending order. -/
def binaryQuadraticDiscriminant (a b c : R) : R := b ^ 2 - 4 * a * c

/-- The two normal-direction pencil and the evaluation pencil have equal discriminants.
The middle coefficient of the evaluation pencil has two signs different from that of
the determinant pencil. This identity does not require characteristic zero. -/
theorem pencil_discriminant_eq_evaluation_discriminant (M N : Matrix (Fin 2) (Fin 2) R) :
    binaryQuadraticDiscriminant (Matrix.det M)
      (M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1)
      (Matrix.det N) =
    binaryQuadraticDiscriminant (M 0 0 * N 1 0 - M 1 0 * N 0 0)
      (M 0 0 * N 1 1 + M 0 1 * N 1 0 - M 1 0 * N 0 1 - M 1 1 * N 0 0)
      (M 0 1 * N 1 1 - M 1 1 * N 0 1) := by
  simp only [binaryQuadraticDiscriminant, Matrix.det_fin_two]
  ring

section Blocks

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I]

/-- The variable residual maps `T₀,T₁` are unrestricted. Thus this identity describes
the actual marked equations, rather than only their fixed-rank zero section. -/
theorem variable_rank_marked_equations {K' L' : Type*} [Fintype K'] [DecidableEq J]
    (A : Matrix J I R) (B : Matrix J K R) (C : Matrix K' I R) (D : Matrix K' K R)
    (E : Matrix J I R) (F : Matrix J L R) (G : Matrix L' I R) (H : Matrix L' L R)
    (T₀ : Matrix L K R) (T₁ : Matrix L' K' R) :
    fromBlocks E F G H * fromBlocks (1 : Matrix I I R) 0 0 T₀ =
        fromBlocks (1 : Matrix J J R) 0 0 T₁ * fromBlocks A B C D ↔
      E = A ∧ F * T₀ = B ∧ G = T₁ * C ∧ H * T₀ = T₁ * D := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul,
    add_zero, zero_add, fromBlocks_inj]

/-- Gaussian elimination with a supplied two-sided inverse. All three matrices live
over the original coefficient ring; localization is only needed to supply `Q`. -/
theorem schur_block_diagonalization [DecidableEq J] (P Q : Matrix I I R)
    (b : Matrix I J R) (c : Matrix J I R) (d : Matrix J J R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    fromBlocks (1 : Matrix I I R) 0 (-c * Q) (1 : Matrix J J R) *
        fromBlocks P b c d *
        fromBlocks (1 : Matrix I I R) (-Q * b) 0 (1 : Matrix J J R) =
      fromBlocks P 0 0 (d - c * Q * b) := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg]
  simp only [Matrix.mul_assoc, hQP, Matrix.mul_one, neg_add_cancel, Matrix.zero_mul]
  rw [← Matrix.mul_assoc P Q b, hPQ, Matrix.one_mul, neg_add_cancel]
  simp only [sub_eq_add_neg, add_comm, neg_zero, add_zero]

end Blocks

section Residues

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The polynomial adjugate residue of a boundary is a combination of the two
determinants. It therefore vanishes in every pair-label quotient. -/
theorem adjugate_extension_boundary (A : Matrix I I R) (B : Matrix J J R)
    (S₀ S₁ : Matrix I J R) :
    A.adjugate * (S₁ * B - A * S₀) * B.adjugate =
      B.det • (A.adjugate * S₁) - A.det • (S₀ * B.adjugate) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.mul_assoc A.adjugate A (S₀ * B.adjugate), adjugate_mul]
  simp only [Matrix.smul_mul, Matrix.one_mul]

/-- The residue expression commutes with coefficient homomorphisms, in particular
with Galois conjugation and passage to pair-label quotient rings. -/
theorem map_adjugate_extension_residue {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix I I R) (B : Matrix J J R) (E : Matrix I J R) :
    (A.adjugate * E * B.adjugate).map f =
      (A.map f).adjugate * E.map f * (B.map f).adjugate := by
  simp only [Matrix.map_mul]
  change f.mapMatrix A.adjugate * E.map f * f.mapMatrix B.adjugate = _
  rw [f.map_adjugate, f.map_adjugate]
  rfl

end Residues

end Matrix
