/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Polynomial.Roots
import AFPublic.StretchedLRFiniteness.Skeleton.Saturation
public import AFPublic.StretchedLRFiniteness.Skeleton.PrimitiveTransfer
public import AFPublic.StretchedLRFiniteness.Skeleton.FormRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.GeometricForms
public import AFPublic.StretchedLRFiniteness.Skeleton.FlagRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.ClassRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.KaehlerRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.ColumnRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.LogRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.IncidenceDominance
public import AFPublic.StretchedLRFiniteness.Skeleton.DivisorCover
public import AFPublic.StretchedLRFiniteness.Skeleton.MarkedCover
public import AFPublic.StretchedLRFiniteness.Skeleton.CurveInterpolation
public import AFPublic.StretchedLRFiniteness.Skeleton.ProfileTerminal
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalMonotoneProof

/-!
# LR Ehrhart polynomials with fixed value at one

We identify a polynomial by all its positive integral evaluations. The zero
and one cases use saturation and generalized Fulton. The case two uses the
extension rank obstruction and sharp reciprocal tree bound. At three we
prove extension survival using transverse slices. For larger coefficients
we evaluate sections at the mark and at moving points on the marked curves and
compare the two fixed divisors.
-/

public section

namespace StretchedLRFiniteness

open LittlewoodRichardson Polynomial

/-- The LR Ehrhart polynomials taking the value `k` at one. The evaluations count
integral points by `LittlewoodRichardson.ehrhart_lrPolytopeAt`. -/
@[expose] def lrEhrhartPolynomials (k : ℕ) : Set ℚ[X] :=
  {p | p.eval 1 = k ∧ ∃ lam μ ν : YoungDiagram,
    ∀ n : ℕ, 1 ≤ n → p.eval (n : ℚ) = lrStretch lam μ ν n}

private theorem positive_evaluations_injective :
    Function.Injective (fun p : ℚ[X] => fun n : ℕ+ => p.eval (n.val : ℚ)) := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℚ)) := by
    intro m n e
    exact Nat.succ.inj (Nat.cast_injective e)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact congrFun h ⟨n + 1, Nat.succ_pos n⟩

/-- Passage from stretching functions to rational polynomials is injective.
This step is independent of the degree bounds. -/
theorem finite_lrEhrhartPolynomials_of_finite_lrStretch {k : ℕ}
    (h : {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}.Finite) :
    (lrEhrhartPolynomials k).Finite := by
  refine (h.image (fun f n => (f n : ℚ))).of_injOn ?_ positive_evaluations_injective.injOn
  rintro p ⟨hp, lam, μ, ν, he⟩
  refine ⟨fun n : ℕ+ => lrStretch lam μ ν n, ⟨lam, μ, ν, rfl, ?_⟩, ?_⟩
  · have h1 := he 1 le_rfl
    rw [Nat.cast_one, hp] at h1
    exact Nat.cast_injective h1.symm
  · funext n
    exact (he n n.pos).symm

/-- At coefficients zero and one every LR Ehrhart polynomial is constant. -/
theorem lrEhrhartPolynomial_eq_constant {k : ℕ} (hk : k ≤ 1) {p : ℚ[X]}
    (hp : p ∈ lrEhrhartPolynomials k) : p = C (k : ℚ) := by
  obtain ⟨hp, lam, μ, ν, he⟩ := hp
  have h1 := he 1 le_rfl
  rw [Nat.cast_one, hp] at h1
  have hv : lrStretch lam μ ν 1 = k := Nat.cast_injective h1.symm
  apply positive_evaluations_injective
  funext n
  exact (he n n.pos).trans (by
    rw [Skeleton.lrStretch_eq_of_le_one (hv.le.trans hk) n.pos, hv]
    exact (eval_C).symm)

/-- Finiteness for the two smallest coefficients. -/
theorem finite_lrEhrhartPolynomials_of_le_one {k : ℕ} (hk : k ≤ 1) :
    (lrEhrhartPolynomials k).Finite := by
  exact (Set.finite_singleton (C (k : ℚ))).subset fun _ hp =>
    lrEhrhartPolynomial_eq_constant hk hp

/-- The reduced numerical minimum alone suffices for the full stretching
statement in `core-completion-of-the-argument`. -/
theorem finite_lrStretch_of_reduced_min (hM : Skeleton.ReducedMinDegreeBoundAboveThree)
    {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  apply (finite_lrStretch_iff_exists_lrDim_le' hk).mpr
  obtain ⟨D, hD⟩ := Skeleton.exists_lrDim_bound_of_terminal_bounds Skeleton.reciprocalReduction
    (Skeleton.terminalBound_of_reduced_min hM) k hk
  exact ⟨D, fun lam μ ν => hD ⟨lam, μ, ν⟩⟩

/-- A single reduced numerical hypothesis suffices for all coefficients. -/
theorem finite_lrEhrhartPolynomials_of_reduced_min
    (hM : Skeleton.ReducedMinDegreeBoundAboveThree) (k : ℕ) :
    (lrEhrhartPolynomials k).Finite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact finite_lrEhrhartPolynomials_of_le_one (by decide)
  · exact finite_lrEhrhartPolynomials_of_finite_lrStretch
      (finite_lrStretch_of_reduced_min hM hk)

/-- The reduced numerical bound in the induction of
`core-completion-of-the-argument`, via the two fixed divisor comparisons. -/
theorem reducedMinDegreeBoundAboveThree : Skeleton.ReducedMinDegreeBoundAboveThree := by
  have h := Skeleton.marked_covers_of_moving_samples
  exact Skeleton.reducedMin_of_residual_forms
    h.terminal.logRecovery.kaehler.flag.geometric.residual

/-- Finiteness of stretched LR functions for a fixed positive coefficient
(`core-completion-of-the-argument`). -/
theorem finite_lrStretch {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite :=
  finite_lrStretch_of_reduced_min reducedMinDegreeBoundAboveThree hk

/-- Finiteness of the LR Ehrhart polynomials with fixed value at one, including zero
(`core-completion-of-the-argument`). -/
theorem finite_lrEhrhartPolynomials (k : ℕ) : (lrEhrhartPolynomials k).Finite :=
  finite_lrEhrhartPolynomials_of_reduced_min reducedMinDegreeBoundAboveThree k

/-- The same finiteness statement with the lattice point counts of the LR polytope
in any number of rows containing the three diagrams. -/
theorem finite_lrPolytopeEhrhartPolynomials (k : ℕ) :
    {p : ℚ[X] | p.eval 1 = k ∧ ∃ (r : ℕ) (lam μ ν : YoungDiagram),
      lam.colLen 0 ≤ r ∧ μ.colLen 0 ≤ r ∧ ν.colLen 0 ≤ r ∧
      ∀ n : ℕ, 1 ≤ n → p.eval (n : ℚ) = (lrPolytopeAt r lam μ ν).ehrhart n}.Finite := by
  apply (finite_lrEhrhartPolynomials k).subset
  rintro p ⟨hp, r, lam, μ, ν, hl, hm, hv, he⟩
  refine ⟨hp, lam, μ, ν, fun n hn ↦ ?_⟩
  rw [he n hn, ehrhart_lrPolytopeAt hl hm hv hn]

end StretchedLRFiniteness
