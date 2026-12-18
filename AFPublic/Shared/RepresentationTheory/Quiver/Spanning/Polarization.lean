/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.Tactic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Arrow multidegrees of semi-invariants -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

section GradedSubstitution

variable {R σ M : Type*} [CommSemiring R] [AddCommMonoid M]
variable (w : σ → M) (g : σ → MvPolynomial σ R)

/-- A substitution preserving the degree of every variable commutes with every
weighted homogeneous projection. -/
theorem weightedHomogeneousComponent_aeval
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (w i))
    (d : M) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent w d (MvPolynomial.aeval g p) =
      MvPolynomial.aeval g (weightedHomogeneousComponent w d p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have he := isWeightedHomogeneous_monomial w e c rfl
    have ht := he.aeval hg
    rw [weightedHomogeneousComponent_of_mem ht,
      weightedHomogeneousComponent_of_mem he]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

end GradedSubstitution

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {a : Q → ℕ}

/-- The arrow label, with its source and target retained. -/
abbrev ArrowIndex (Q : Type v) [Quiver.{w} Q] := Σ i : Q, Σ j : Q, (i ⟶ j)

/-- Each arrow-entry variable has degree one in its own arrow and zero in all others. -/
def arrowWeight (x : RepVar a) : ArrowIndex Q →₀ ℕ := Finsupp.single x.1 1

/-- Projection onto a prescribed arrow multidegree. -/
def arrowComponent (d : ArrowIndex Q →₀ ℕ) :
    MvPolynomial (RepVar a) k →ₗ[k] MvPolynomial (RepVar a) k :=
  weightedHomogeneousComponent arrowWeight d

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Changing vertex bases mixes matrix entries only within the same arrow. -/
theorem matrixGaugePullback_X_isWeightedHomogeneous
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) (x : RepVar a) :
    (matrixGaugePullback U (X x)).IsWeightedHomogeneous arrowWeight (arrowWeight x) := by
  classical
  simp only [matrixGaugePullback, aeval_X, Matrix.mul_apply, Matrix.map_apply,
    representationMatrix]
  apply IsWeightedHomogeneous.sum
  intro t _
  have hsum : (∑ s, C (((U x.1.2.1)⁻¹).val x.2.1 s) *
      X (⟨x.1, s, t⟩ : RepVar a)).IsWeightedHomogeneous arrowWeight (arrowWeight x) := by
    apply IsWeightedHomogeneous.sum
    exact fun s _ ↦ (isWeightedHomogeneous_X k arrowWeight (⟨x.1, s, t⟩ : RepVar a)).C_mul _
  simpa only [add_zero] using hsum.mul
    (isWeightedHomogeneous_C arrowWeight ((U x.1.1).val t x.2.2))

/-- Arrow projections commute with inverse gauge pullback. -/
theorem arrowComponent_polynomialGaugePullback [Infinite k]
    (d : ArrowIndex Q →₀ ℕ) (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k))
    (p : MvPolynomial (RepVar a) k) :
    arrowComponent d (polynomialGaugePullback a g p) =
      polynomialGaugePullback a g (arrowComponent d p) := by
  let U := matricesOfLinearGauge g
  have hU : linearGaugeOfMatrices U = g := linearGaugeOfMatrices_matricesOfLinearGauge g
  rw [← hU, ← matrixGaugePullback_eq_polynomialGaugePullback,
    ← matrixGaugePullback_eq_polynomialGaugePullback]
  change weightedHomogeneousComponent arrowWeight d (MvPolynomial.aeval _ p) =
    MvPolynomial.aeval _ (weightedHomogeneousComponent arrowWeight d p)
  apply weightedHomogeneousComponent_aeval
  intro x
  simpa only [matrixGaugePullback, aeval_X] using
    matrixGaugePullback_X_isWeightedHomogeneous U x

/-- Every arrow multidegree component retains the original determinant character. -/
theorem arrowComponent_mem_semiInvariants [Infinite k] {θ : Q → ℤ}
    {p : MvPolynomial (RepVar a) k} (hp : p ∈ semiInvariants k a θ)
    (d : ArrowIndex Q →₀ ℕ) : arrowComponent d p ∈ semiInvariants k a θ := by
  intro g
  rw [← arrowComponent_polynomialGaugePullback, hp g, map_smul]

end Quiver.RepSpace.Spanning
