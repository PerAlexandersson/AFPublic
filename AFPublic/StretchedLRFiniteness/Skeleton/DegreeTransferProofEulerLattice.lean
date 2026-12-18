/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DegreeTransferProofThreeArmMetric
public import TauCeti.LinearAlgebra.Matrix.LDU
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces

/-! # Unimodularity of the actual acyclic-quiver Euler matrix -/

@[expose] public section

noncomputable section

namespace DegreeTransferEulerLattice

open Matrix Quiver.RepSpace

variable (R Q : Type*) [CommRing R] [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- The actual Euler matrix over any commutative coefficient ring. -/
def eulerMatrix : Matrix Q Q R := by
  classical
  exact fun i j ↦ (if i = j then 1 else 0) - Fintype.card (i ⟶ j)

omit [Fintype Q] in
/-- Equal-height diagonal blocks are identities and all entries below them vanish. -/
theorem eulerMatrix_blockUnitriangular {h : Q → ℕ} (hQ : IsAcyclicBy h) :
    Matrix.BlockUnitriangular (eulerMatrix R Q) h := by
  classical
  apply Matrix.blockUnitriangular_iff.mpr
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hne : i ≠ j := by intro he; subst j; exact (lt_irrefl _ hij)
    have hempty : IsEmpty (i ⟶ j) := ⟨fun f ↦ by
      have hp := hQ i j ⟨f⟩
      lia⟩
    let := hempty
    simp [eulerMatrix, hne]
  · intro i j hij
    have hempty : IsEmpty (i ⟶ j) := ⟨fun f ↦ by
      have hp := hQ i j ⟨f⟩
      lia⟩
    let := hempty
    simp [eulerMatrix, Matrix.one_apply]

/-- Acyclicity gives determinant one even when many vertices have the same height. -/
theorem eulerMatrix_det {h : Q → ℕ} (hQ : IsAcyclicBy h) :
    (eulerMatrix R Q).det = 1 :=
  (eulerMatrix_blockUnitriangular R Q hQ).det_eq_one

/-- The nonsingularity required by the finite-source-pairing argument is algebraic. -/
theorem eulerMatrix_isUnit {h : Q → ℕ} (hQ : IsAcyclicBy h) :
    IsUnit (eulerMatrix R Q) := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [eulerMatrix_det R Q hQ]
  exact isUnit_one

/-- Matrix coordinates agree with the integer Euler pairing used by the quiver API. -/
theorem eulerMatrix_pairing_int (d e : Q → ℤ) :
    (eulerForm Q d e : ℝ) =
      (fun i ↦ (d i : ℝ)) ⬝ᵥ eulerMatrix ℝ Q *ᵥ (fun i ↦ (e i : ℝ)) := by
  classical
  have happ (i : Q) :
      (eulerMatrix ℝ Q *ᵥ (fun j ↦ (e j : ℝ))) i =
        (e i : ℝ) - ∑ j, (Fintype.card (i ⟶ j) : ℝ) * e j := by
    simp [eulerMatrix, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp only [eulerForm, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    dotProduct, happ, mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end DegreeTransferEulerLattice
