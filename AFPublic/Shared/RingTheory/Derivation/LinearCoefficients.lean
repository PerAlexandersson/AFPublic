/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.RationalExtension
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-!
# Linear changes of rational coefficients

A family of derivations of a rational function field can be combined with
independent linear parameters. The resulting derivation fixes those parameters
and takes every coefficient to a polynomial of degree at most one.
-/

public section

namespace Derivation

open MvPolynomial

variable {k σ τ : Type} [Field k] [Fintype σ]

local notation "A" => MvPolynomial τ k
local notation "F" => FractionRing A
local notation "P" => MvPolynomial σ F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω

/-- Prescribe a linear displacement on the original variables, with coefficients
in their own function field. Denominators involve no parameter variables. -/
theorem exists_linear_displacement (v : σ → τ → F) :
    ∃ D : Derivation k Ω Ω,
      (∀ r : F, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q) ∧
      (∀ i : σ, D (ρ (X i)) = 0) ∧
      ∀ j : τ, D (ρ (C (algebraMap A F (X j)))) =
        ∑ i, ρ (X i) * ρ (C (v i j)) := by
  choose d hd using fun i => exists_rational_derivation (v i)
  choose E he hx using fun i => exists_rational_extension (d i) (fun _ : σ => 0)
  refine ⟨∑ i, ρ (X i) • E i, ?_, ?_, ?_⟩
  · intro r
    refine ⟨∑ i, X i * C (d i r), ?_, ?_⟩
    · apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp)
    · simp only [sum_apply, smul_apply, smul_eq_mul, he, map_sum, map_mul]
  · intro i
    simp [hx]
  · intro j
    simp only [sum_apply, smul_apply, smul_eq_mul, he, hd]

end Derivation
