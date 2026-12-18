/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Data.Option.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # Clearing a common denominator by one homogeneous coordinate -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k] [Fintype σ]

/-- Homogenize to prescribed degree `D`, with the additional coordinate `none`. -/
def homogeneousLift (D : ℕ) (p : MvPolynomial σ k) : MvPolynomial (Option σ) k :=
  ∑ d ∈ p.support, C (p.coeff d) * X none ^ (D - ∑ i, d i) *
    ∏ i, X (some i) ^ d i

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Setting the additional coordinate to one recovers the original polynomial. -/
theorem aeval_homogeneousLift_one (D : ℕ) (p : MvPolynomial σ k) (v : σ → A) :
    aeval (Option.elim' 1 v) (homogeneousLift D p) = aeval v p := by
  classical
  rw [homogeneousLift, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim'_none,
    Option.elim'_some, one_pow, mul_one, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Homogenization of a polynomial of degree at most `D` scales by the `D`th power. -/
theorem aeval_homogeneousLift_scale (D : ℕ) (p : MvPolynomial σ k)
    (hp : p.totalDegree ≤ D) (v : Option σ → A) (z : A) :
    aeval (fun i ↦ z * v i) (homogeneousLift D p) =
      z ^ D * aeval v (homogeneousLift D p) := by
  classical
  simp only [homogeneousLift, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (∑ i, d i) ≤ D := by
    have h := (le_totalDegree hd).trans hp
    simpa only [Finsupp.sum_fintype d (fun (_ : σ) (e : ℕ) ↦ e) (fun _ ↦ rfl)] using h
  simp only [map_mul, map_pow, map_prod, aeval_C, aeval_X, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    _ = z ^ ((D - ∑ i, d i) + ∑ i, d i) *
        (algebraMap k A (p.coeff d) * v none ^ (D - ∑ i, d i) *
          ∏ i, v (some i) ^ d i) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel hdeg]

/-- Evaluation on `(d, d*v)` clears the denominator with exactly the chosen degree. -/
theorem aeval_homogeneousLift_mul (D : ℕ) (p : MvPolynomial σ k)
    (hp : p.totalDegree ≤ D) (v : σ → A) (d : A) :
    aeval (Option.elim' d (fun i ↦ d * v i)) (homogeneousLift D p) =
      d ^ D * aeval v p := by
  have h : Option.elim' d (fun i ↦ d * v i) =
      fun i ↦ d * Option.elim' 1 v i := by
    funext i
    cases i <;> simp
  rw [h, aeval_homogeneousLift_scale D p hp, aeval_homogeneousLift_one]

/-- Independent auxiliary homogeneous coordinates force every relation cleared
by their common denominator to be zero. No localization is needed. -/
theorem eq_zero_of_homogeneousLift_relation
    {R B : Type*} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    (f : R →ₐ[k] B) (z : B) (d : R) (N : σ → R)
    (hA : AlgebraicIndependent k (fun i : Option σ ↦ z * f (Option.elim' d N i)))
    (p : MvPolynomial σ k)
    (hp : aeval (Option.elim' d N) (homogeneousLift p.totalDegree p) = 0) : p = 0 := by
  have hzero : aeval (fun i : Option σ ↦ z * f (Option.elim' d N i))
      (homogeneousLift p.totalDegree p) = 0 := by
    rw [aeval_homogeneousLift_scale _ _ le_rfl]
    have he := comp_aeval_apply (f := Option.elim' d N) f
      (homogeneousLift p.totalDegree p)
    rw [← he, hp, map_zero, mul_zero]
  have hH : homogeneousLift p.totalDegree p = 0 :=
    algebraicIndependent_iff_injective_aeval.mp hA (by simpa using hzero)
  have h := congrArg (aeval (Option.elim' 1 (X : σ → MvPolynomial σ k))) hH
  simpa only [aeval_homogeneousLift_one, aeval_X_left_apply, map_zero] using h

end MvPolynomial
