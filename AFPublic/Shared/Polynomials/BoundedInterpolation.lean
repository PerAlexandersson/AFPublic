/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Finiteness by bounded interpolation, and degree bounds from growth

* A polynomial of degree at most `D` over a field is determined by its values at `D + 1`
  distinct points. Hence only finitely many such polynomials take values in prescribed finite
  sets at those points. In characteristic zero, only finitely many polynomials of degree at
  most `D` take bounded integer values at `1, …, D + 1`. This is the interpolation step of the
  main finiteness theorem (`thm:main`, `docs/FlaggedSkewKostka/PROOF.md`, Section 8).
* A polynomial with `|p(n)| ≤ C n^D` for all large natural numbers `n` has degree at most `D`.
  This turns a counting bound into a degree bound (`FORMALIZATION_PLAN.md`, Section 3.4).

## Main declarations

* `Polynomial.finite_of_natDegree_le_of_eval_mem`: finitely many polynomials of bounded degree
  with values in finite sets at distinct nodes.
* `Polynomial.finite_of_natDegree_le_of_eval_bounded`: finitely many polynomials of degree at
  most `D` with bounded integer values at `1, …, D + 1`.
* `Polynomial.natDegree_le_of_eventually_le`: a polynomial growth bound bounds the degree.
-/

public section

open Filter

namespace Polynomial

section Interpolation

variable {K : Type*} [Field K]

/-- Only finitely many polynomials of degree at most `D` take values in given finite sets
`V i` at `D + 1` distinct nodes `x i`. -/
theorem finite_of_natDegree_le_of_eval_mem (D : ℕ) {x : Fin (D + 1) → K}
    (hx : Function.Injective x) {V : Fin (D + 1) → Set K} (hV : ∀ i, (V i).Finite) :
    {p : K[X] | p.natDegree ≤ D ∧ ∀ i, p.eval (x i) ∈ V i}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun p i => p.eval (x i)) (t := Set.univ.pi V)
    (fun p hp => Set.mem_univ_pi.mpr hp.2) (fun p hp p' hp' h => ?_)
    (Set.Finite.pi hV)
  refine eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image x) ?_ ?_
  · rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    refine (degree_sub_le _ _).trans_lt ?_
    refine max_lt ((degree_le_of_natDegree_le hp.1).trans_lt ?_)
      ((degree_le_of_natDegree_le hp'.1).trans_lt ?_) <;>
    exact_mod_cast Nat.lt_succ_self D
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact congrFun h i

/-- Only finitely many polynomials of degree at most `D` over a field of characteristic zero
take integer values of absolute value at most `B n` at the nodes `n = 1, …, D + 1`. -/
theorem finite_of_natDegree_le_of_eval_bounded [CharZero K] (D : ℕ) (B : ℕ → ℤ) :
    {p : K[X] | p.natDegree ≤ D ∧
      ∀ n ∈ Finset.Icc 1 (D + 1), ∃ m : ℤ, p.eval (n : K) = m ∧ |m| ≤ B n}.Finite := by
  refine (finite_of_natDegree_le_of_eval_mem D (x := fun i => (((i : ℕ) + 1 : ℕ) : K))
    (fun i j h => Fin.ext (by
      have h' : (i : ℕ) + 1 = (j : ℕ) + 1 := Nat.cast_injective (R := K) h
      lia))
    (V := fun i => (fun m : ℤ => (m : K)) '' Set.Icc (-B ((i : ℕ) + 1)) (B ((i : ℕ) + 1)))
    (fun i => (Set.finite_Icc _ _).image _)).subset ?_
  rintro p ⟨hp, hval⟩
  refine ⟨hp, fun i => ?_⟩
  obtain ⟨m, hm, hmB⟩ := hval ((i : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  exact ⟨m, Set.mem_Icc.mpr (abs_le.mp hmB), hm.symm⟩

end Interpolation

section Growth

variable {𝕜 : Type*}

/-- A polynomial with `|p(n)| ≤ C n^D` for all large natural numbers `n` has degree at
most `D`. -/
theorem natDegree_le_of_eventually_le [NormedField 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜] [Archimedean 𝕜] {p : 𝕜[X]} {D : ℕ} {C : 𝕜}
    (h : ∀ᶠ n : ℕ in atTop, |p.eval (n : 𝕜)| ≤ C * (n : 𝕜) ^ D) : p.natDegree ≤ D := by
  by_contra! hD
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hD
  have hdeg : (X ^ D : 𝕜[X]).degree < p.degree := by
    rw [degree_X_pow, degree_eq_natDegree hp]
    exact_mod_cast hD
  have ht := (abs_div_tendsto_atTop_atTop_of_degree_gt hdeg
    (pow_ne_zero _ X_ne_zero)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.and ((ht.eventually_gt_atTop C).and (eventually_ge_atTop 1)))
  obtain ⟨h₁, h₂, h₃⟩ := hN N le_rfl
  simp only [Function.comp_apply, eval_pow, eval_X] at h₂
  have hpos : (0 : 𝕜) < (N : 𝕜) ^ D := pow_pos (by exact_mod_cast h₃) D
  rw [abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at h₂
  exact absurd h₁ (not_le.mpr h₂)

end Growth

end Polynomial
