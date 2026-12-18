/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
public import Mathlib.Algebra.DualNumber

/-! # Rectangular matrix jets and polynomial gauge numerators -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Matrix

variable {k m n p : Type*} [Field k]

/-- A rectangular matrix over the dual numbers, specified by its two components. -/
def firstJet (A dA : Matrix m n k) : Matrix m n (DualNumber k) :=
  fun i j ↦ ⟨A i j, dA i j⟩

omit [Field k] in
@[simp]
theorem firstJet_apply (A dA : Matrix m n k) (i : m) (j : n) :
    firstJet A dA i j = (⟨A i j, dA i j⟩ : DualNumber k) := rfl

/-- The first-order product rule for rectangular matrices. -/
theorem firstJet_mul [Fintype n] (A dA : Matrix m n k) (B dB : Matrix n p k) :
    firstJet A dA * firstJet B dB = firstJet (A * B) (dA * B + A * dB) := by
  refine Matrix.ext fun i j ↦ ?_
  apply TrivSqZeroExt.ext
  · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      firstJet, TrivSqZeroExt.fst_mk]
  · simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, firstJet,
      DualNumber.snd_mul, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
      Matrix.add_apply, Finset.sum_add_distrib]
    ring

@[simp]
theorem firstJet_one [DecidableEq n] :
    firstJet (1 : Matrix n n k) 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j
  · subst j
    apply TrivSqZeroExt.ext <;> simp [firstJet]
  · apply TrivSqZeroExt.ext <;> simp [firstJet, h]

/-- The gauge matrix `I + epsilon*H`, with inverse `I - epsilon*H`. -/
def infinitesimalUnit [Fintype n] [DecidableEq n] (H : Matrix n n k) :
    (Matrix n n (DualNumber k))ˣ where
  val := firstJet 1 H
  inv := firstJet 1 (-H)
  val_inv := by rw [firstJet_mul]; simp
  inv_val := by rw [firstJet_mul]; simp

@[simp]
theorem coe_infinitesimalUnit [Fintype n] [DecidableEq n] (H : Matrix n n k) :
    (↑(infinitesimalUnit H) : Matrix n n (DualNumber k)) = firstJet 1 H := rfl

@[simp]
theorem coe_inv_infinitesimalUnit [Fintype n] [DecidableEq n] (H : Matrix n n k) :
    (↑(infinitesimalUnit H)⁻¹ : Matrix n n (DualNumber k)) = firstJet 1 (-H) := rfl

/-- An adjugate of a unit is its determinant times its unit inverse. -/
theorem adjugate_unit_eq {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (u : (Matrix n n R)ˣ) :
    (↑u : Matrix n n R).adjugate = (↑u : Matrix n n R).det • (↑u⁻¹ : Matrix n n R) := by
  calc
    _ = (↑u⁻¹ : Matrix n n R) * ((↑u : Matrix n n R) *
        (↑u : Matrix n n R).adjugate) := by simp
    _ = _ := by rw [mul_adjugate, mul_smul_comm, mul_one]

end Matrix

namespace Matrix

variable {k m n : Type*} [Field k]

/-- Split a matrix jet into its constant and infinitesimal parts. -/
theorem firstJet_eq_inl_add_smul (A dA : Matrix m n k) :
    firstJet A dA = A.map (algebraMap k (DualNumber k)) +
      (DualNumber.eps : DualNumber k) • dA.map (algebraMap k (DualNumber k)) := by
  refine Matrix.ext fun i j ↦ ?_
  apply TrivSqZeroExt.ext <;>
    simp [firstJet, TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]

end Matrix
