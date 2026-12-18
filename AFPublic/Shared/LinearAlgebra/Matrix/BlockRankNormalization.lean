/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialRankNormalization
public import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic

/-! # Constant normalization respecting all summands -/

public section

noncomputable section

namespace Matrix

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]
  {ι : β → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

namespace ConstantRankNormalization

variable {A : ∀ i, Matrix (ι i) (ι i) K} {c : β → ℕ}

/-- Enumerate the regular and residual coordinates separately. -/
def blockIndex (q : ∀ i, ConstantRankNormalization (A i) (c i)) {s : ℕ}
    (e : (Σ i, Fin (c i)) ≃ Fin s) :
    (Σ i, ι i) ≃ Fin (Fintype.card (Σ i, Fin (q i).regular)) ⊕ Fin s :=
  (Equiv.sigmaCongrRight (fun i ↦ (q i).index)).trans
    ((Equiv.sigmaSumDistrib _ _).trans
      (Equiv.sumCongr (Fintype.equivFin _) e))

set_option backward.isDefEq.respectTransparency false in
/-- Local normal forms assemble into one constant normal form. In particular these
changes preserve block support, unlike arbitrary bases of the full kernel and cokernel. -/
def blockDiagonal (q : ∀ i, ConstantRankNormalization (A i) (c i)) {s : ℕ}
    (e : (Σ i, Fin (c i)) ≃ Fin s) :
    ConstantRankNormalization (Matrix.blockDiagonal' A) s where
  regular := Fintype.card (Σ i, Fin (q i).regular)
  index := blockIndex q e
  left := Matrix.blockDiagonal' (fun i ↦ (q i).left)
  right := Matrix.blockDiagonal' (fun i ↦ (q i).right)
  left_isUnit := (Pi.isUnit_iff.mpr (fun i ↦ (q i).left_isUnit)).map
    (Matrix.blockDiagonal'RingHom ι K)
  right_isUnit := (Pi.isUnit_iff.mpr (fun i ↦ (q i).right_isUnit)).map
    (Matrix.blockDiagonal'RingHom ι K)
  normal := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      rw [blockDiagonal'_apply_eq, (q i).normal]
      cases ha : (q i).index a <;> cases hb : (q i).index b <;>
        simp [blockIndex, ha, hb, Matrix.one_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hij]
      cases ha : (q i).index a <;> cases hb : (q j).index b <;>
        simp [blockIndex, ha, hb, hij]

end ConstantRankNormalization

omit [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι i)] in
/-- A heterogeneous block diagonal acts separately on each summand. -/
theorem blockDiagonal'_mulVec_apply {ν : β → Type*} [∀ i, Fintype (ν i)]
    (M : ∀ i, Matrix (ι i) (ν i) K) (x : (Σ i, ν i) → K) (i : β) (a : ι i) :
    (blockDiagonal' M *ᵥ x) ⟨i, a⟩ = (M i *ᵥ fun b ↦ x ⟨i, b⟩) a := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro j hj
    simp only [blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul, Finset.sum_const_zero]

omit [∀ i, DecidableEq (ι i)] in
set_option backward.isDefEq.respectTransparency false in
/-- Left and right block changes act independently on each rectangular block. -/
theorem blockDiagonal_mul_mul_blockDiagonal_apply
    (V U : ∀ i, Matrix (ι i) (ι i) K) (E : Matrix (Σ i, ι i) (Σ i, ι i) K)
    (i j : β) (a : ι i) (b : ι j) :
    (blockDiagonal' V * E * blockDiagonal' U) ⟨i, a⟩ ⟨j, b⟩ =
      (V i * E.submatrix (Sigma.mk i) (Sigma.mk j) * U j) a b := by
  classical
  change (∑ d : Σ i, ι i, (∑ e : Σ i, ι i,
    blockDiagonal' V ⟨i, a⟩ e * E e d) * blockDiagonal' U d ⟨j, b⟩) =
      ∑ d : ι j, (∑ e : ι i, V i a e * E ⟨i, e⟩ ⟨j, d⟩) * U j d b
  simp only [Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp only [blockDiagonal'_apply_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.sum_eq_single i]
    · simp only [blockDiagonal'_apply_eq]
    · intro k hk
      simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul, Finset.sum_const_zero]
  · intro k hk
    simp only [blockDiagonal'_apply_ne _ _ _ hk, mul_zero, Finset.sum_const_zero]

namespace ConstantRankNormalization

set_option backward.isDefEq.respectTransparency false in
/-- The induced residual coefficient is the local row and column changes applied to
the corresponding rectangular original block. -/
theorem blockDiagonal_residual_entry {A : ∀ i, Matrix (ι i) (ι i) K} {c : β → ℕ}
    (q : ∀ i, ConstantRankNormalization (A i) (c i)) {s : ℕ}
    (e : (Σ i, Fin (c i)) ≃ Fin s) (E : Matrix (Σ i, ι i) (Σ i, ι i) K)
    (i j : Fin s) :
    ((blockDiagonal q e).left * E * (blockDiagonal q e).right)
      ((blockDiagonal q e).index.symm (Sum.inr i))
      ((blockDiagonal q e).index.symm (Sum.inr j)) =
      ((q (e.symm i).1).left * E.submatrix (Sigma.mk (e.symm i).1)
        (Sigma.mk (e.symm j).1) * (q (e.symm j).1).right)
          ((q (e.symm i).1).index.symm (Sum.inr (e.symm i).2))
          ((q (e.symm j).1).index.symm (Sum.inr (e.symm j).2)) := by
  exact blockDiagonal_mul_mul_blockDiagonal_apply
    (fun k ↦ (q k).left) (fun k ↦ (q k).right) E (e.symm i).1 (e.symm j).1
    ((q (e.symm i).1).index.symm (Sum.inr (e.symm i).2))
    ((q (e.symm j).1).index.symm (Sum.inr (e.symm j).2))

end ConstantRankNormalization

end Matrix
