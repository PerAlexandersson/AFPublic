/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Simultaneous nonvanishing at positive integer points

We apply Mathlib's infinite-box extensionality theorem to the positive natural
numbers in a characteristic-zero domain. Its proof already supplies induction
on variables and the univariate finite-root argument. No finiteness assumption
on the variable type is needed, since each polynomial has finite support.
-/

public section

namespace MvPolynomial

variable {σ ι R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- A nonzero polynomial has a nonzero value at positive integer coordinates. -/
theorem exists_eval_natCast_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ w : σ → ℕ, (∀ i, 0 < w i) ∧ eval (fun i ↦ (w i : R)) p ≠ 0 := by
  classical
  let s : Set R := Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : R))
  have hs : s.Infinite := Set.infinite_range_of_injective (by
    intro m n h
    exact Nat.succ_injective (Nat.cast_injective h))
  by_contra! h
  apply hp
  apply funext_set (fun _ ↦ s) (fun _ ↦ hs)
  intro x hx
  have hx' : ∀ i, ∃ n : ℕ, ((n + 1 : ℕ) : R) = x i := fun i ↦ hx i (Set.mem_univ i)
  choose w hw using hx'
  have he := h (fun i ↦ w i + 1) (fun _ ↦ Nat.zero_lt_succ _)
  simpa only [hw, map_zero] using he

/-- One positive integer point simultaneously avoids a finite family of zeros. -/
theorem exists_forall_eval_natCast_ne_zero (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ w : σ → ℕ, (∀ j, 0 < w j) ∧
      ∀ i ∈ s, eval (fun j ↦ (w j : R)) (p i) ≠ 0 := by
  classical
  obtain ⟨w, hw, he⟩ := exists_eval_natCast_ne_zero (Finset.prod_ne_zero_iff.mpr hp)
  refine ⟨w, hw, ?_⟩
  have hprod : (∏ i ∈ s, eval (fun j ↦ (w j : R)) (p i)) ≠ 0 := by
    simpa only [map_prod] using he
  exact Finset.prod_ne_zero_iff.mp hprod

/-- Restriction polynomials can use different subsets of a common variable set.
Injective variable inclusions preserve nonzeroness, and all restrictions of one
positive integer vector simultaneously avoid the given zeros. -/
theorem exists_forall_eval_natCast_comp_ne_zero (s : Finset ι) (τ : ι → Type*)
    (f : ∀ i, τ i → σ) (hf : ∀ i, Function.Injective (f i))
    (p : ∀ i, MvPolynomial (τ i) R) (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ w : σ → ℕ, (∀ j, 0 < w j) ∧
      ∀ i ∈ s, eval (fun j ↦ (w (f i j) : R)) (p i) ≠ 0 := by
  classical
  have hrename : ∀ i ∈ s, rename (f i) (p i) ≠ 0 := by
    intro i hi h
    apply hp i hi
    exact (rename_injective (f i) (hf i)).eq_iff.mp (by simpa using h)
  obtain ⟨w, hw, he⟩ := exists_forall_eval_natCast_ne_zero s
    (fun i ↦ rename (f i) (p i)) hrename
  exact ⟨w, hw, fun i hi ↦ by simpa only [eval_rename, Function.comp_def] using he i hi⟩

end MvPolynomial

namespace Polynomial

variable {ι R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The univariate positive integer avoidance lemma, for a finite family. -/
theorem exists_forall_eval_natCast_ne_zero (s : Finset ι) (p : ι → Polynomial R)
    (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ z : ℕ, 0 < z ∧ ∀ i ∈ s, (p i).eval (z : R) ≠ 0 := by
  classical
  let q := ∏ i ∈ s, p i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  have hs : (Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : R))).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h ↦ Nat.succ_injective (Nat.cast_injective h))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hs.exists_notMem_finite (finite_setOfPred_isRoot hq)
  refine ⟨n + 1, Nat.zero_lt_succ n, ?_⟩
  apply Finset.prod_ne_zero_iff.mp
  simpa only [q, Set.mem_ofPred_eq, IsRoot, eval_prod] using hn

end Polynomial
