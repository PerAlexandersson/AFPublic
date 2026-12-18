/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ClearedChange
import AFPublic.Shared.LinearAlgebra.Matrix.ChangeDenominator
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Changing the splitting denominator -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

/-- The ideal of denominators clearing the class of a rational matrix
modulo the columns of the presentation. -/
@[expose] def liftDenominators (A V : PMat) (s : Poly) : Ideal Poly where
  carrier := {u | ∃ S T : PMat, u • V = A * S + s • T}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro u v ⟨S, T, h⟩ ⟨P, R, h'⟩
    exact ⟨S + P, T + R, by rw [add_smul, h, h', Matrix.mul_add, smul_add]; abel⟩
  smul_mem' := by
    rintro c u ⟨S, T, h⟩
    refine ⟨c • S, c • T, ?_⟩
    rw [smul_eq_mul, ← smul_smul, h, smul_add, Matrix.mul_smul, smul_comm c s]

open Classical in
/-- A rational splitting with any denominator prime to the equation,
regular as a cokernel map on the semistable part of the divisor. -/
@[expose] def RegularSplitting (a : Q → ℕ) {b : Q → ℕ}
    (A J : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop :=
  ∃ (s : MvPolynomial (RepVar b) ℂ) (V W : Matrix (AIdx a b) (AIdx a b)
      (MvPolynomial (RepVar b) ℂ)),
    IsRelPrime A.det s ∧ s • J + V * A = A * W ∧
    ∀ B : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) B →
      eval (arrowCoords b b ℂ B) A.det = 0 →
      ∃ u ∈ liftDenominators A V s, eval (arrowCoords b b ℂ B) u ≠ 0

open Classical in
/-- A regular rational splitting can be written on any principal chart
contained in the semistable locus. -/
theorem RegularSplitting.clear {A J : PMat} (h : RegularSplitting a A J)
    (hf : A.det ≠ 0) (d : Poly) (hd : ∀ B : CoordRep ℂ Q b,
      eval (arrowCoords b b ℂ B) d ≠ 0 → IsSemistable (coordLeftEulerWeight a) B) :
    ∃ n : ℕ, 0 < n ∧ ∃ T : PMat, IsClearedLift a A J T (d ^ n) := by
  obtain ⟨s, V, W, hs, he, hreg⟩ := h
  let I := liftDenominators A V s
  have hm : A.det ∈ I := by
    refine ⟨A.adjugate * V, 0, ?_⟩
    rw [smul_zero, add_zero, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul]
  have hloc (B : CoordRep ℂ Q b) (hB : IsSemistable (coordLeftEulerWeight a) B) :
      ∃ u ∈ I, eval (arrowCoords b b ℂ B) u ≠ 0 := by
    by_cases h0 : eval (arrowCoords b b ℂ B) A.det = 0
    · exact hreg B hB h0
    · exact ⟨_, hm, h0⟩
  have hr : d ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨B, rfl⟩ : ∃ B : CoordRep ℂ Q b, arrowCoords b b ℂ B = x :=
      (arrowCoords b b ℂ).surjective _
    by_contra hn
    obtain ⟨u, hu, hne⟩ := hloc B (hd B hn)
    exact hne (hx u hu)
  obtain ⟨m, hm'⟩ := hr
  obtain ⟨S, T, hT⟩ := show d ^ (m + 1) ∈ I from I.pow_mem_of_pow_mem hm' (by lia)
  refine ⟨m + 1, Nat.succ_pos _, T, ?_,
    Matrix.change_denominator_equation A J V S T W s _ hf hs he hT⟩
  intro B hB
  obtain ⟨u, ⟨P, R, hu⟩, hne⟩ := hloc B hB
  obtain ⟨Z, hz⟩ := Matrix.change_denominator_local A V S T P R s _ u hf hs hT hu
  exact ⟨u, hne, Z, R, hz⟩

end Quiver.RepSpace
