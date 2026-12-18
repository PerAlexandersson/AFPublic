/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.QuasiPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Univariate quasi-polynomials

A function `f : ℤ → K` is a quasi-polynomial of period `N` (`IsQuasiPolynomial₁ N f`) if it is
one on `Unit → ℤ`, that is `m ↦ f (r + N * m)` is a polynomial for every `r`. Over a field of
characteristic zero, `f` then agrees on every residue class `r + Nℤ` with a unique polynomial in
`n`, its *constituent* at `r`.

The main result is the period collapse used for Ehrhart polynomials
(`FORMALIZATION_PLAN.md`, Section 3.8): a quasi-polynomial that agrees with a polynomial `p` for
all large `n` agrees with `p` everywhere. If a function `f` only agrees with a quasi-polynomial
for `n ≥ n₀` (an Ehrhart function for `n ≥ 1`), it agrees with `p` for `n ≥ n₀`.

## Main declarations

* `IsQuasiPolynomial₁ N f` and `isQuasiPolynomial₁_iff`.
* `IsQuasiPolynomial.isQuasiPolynomial₁_comp_smul_add`: restriction to a line `n ↦ n • v + w`.
* `IsQuasiPolynomial₁.constituent`, `eval_constituent`, `eq_constituent`,
  `constituent_eq_of_modEq`, `natDegree_constituent_eq_of_modEq`.
* `IsQuasiPolynomial₁.eq_poly_of_eventuallyEq`, `eq_poly_of_eventuallyEq_of_eq`.
-/

@[expose] public section

open Polynomial

variable {σ K : Type*}

section CommRing

variable [CommRing K]

/-- A function `g : ℤ → K` composed with the coordinate of `Unit → ℤ` is a polynomial function if
and only if it is the evaluation of a polynomial. -/
theorem isPolynomialFunction_unit_iff {g : ℤ → K} :
    IsPolynomialFunction (fun x : Unit → ℤ ↦ g (x ())) ↔
      ∃ p : K[X], ∀ m : ℤ, g m = p.eval (m : K) := by
  constructor
  · intro hg
    obtain ⟨p, hp⟩ := hg.induction_on
      (motive := fun h ↦ ∃ p : K[X], ∀ m : ℤ, h (fun _ ↦ m) = p.eval (m : K))
      (fun c ↦ ⟨C c, fun _ ↦ by simp⟩)
      (fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, fun m ↦ by simp [hp, hq]⟩)
      (fun _ _ ⟨p, hp⟩ ↦ ⟨p * X, fun m ↦ by simp [hp]⟩)
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    simp only [hp, eval_eq_sum_range]
    exact IsPolynomialFunction.sum _ fun n _ ↦
      (IsPolynomialFunction.const _).mul ((IsPolynomialFunction.coord ()).pow n)

/-- A function `f : ℤ → K` is a *quasi-polynomial of period `N`* if `0 < N` and
`m ↦ f (r + N * m)` is a polynomial for every `r` (see `isQuasiPolynomial₁_iff`). It is the
case `σ = Unit` of `IsQuasiPolynomial`. -/
def IsQuasiPolynomial₁ (N : ℕ) (f : ℤ → K) : Prop :=
  IsQuasiPolynomial N fun x : Unit → ℤ ↦ f (x ())

theorem isQuasiPolynomial₁_iff {N : ℕ} {f : ℤ → K} :
    IsQuasiPolynomial₁ N f ↔
      0 < N ∧ ∀ r : ℤ, ∃ p : K[X], ∀ m : ℤ, f (r + N * m) = p.eval (m : K) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun r ↦ ?_⟩, fun ⟨hN, hf⟩ ↦ ⟨hN, fun r ↦ ?_⟩⟩
  · have h := hf.2 fun _ ↦ r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact (isPolynomialFunction_unit_iff (g := fun m ↦ f (r + N * m))).mp h
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (isPolynomialFunction_unit_iff (g := fun m ↦ f (r () + N * m))).mpr (hf (r ()))

/-- A polynomial is a quasi-polynomial of every positive period. -/
theorem Polynomial.isQuasiPolynomial₁ (p : K[X]) {N : ℕ} (hN : 0 < N) :
    IsQuasiPolynomial₁ N fun n : ℤ ↦ p.eval (n : K) :=
  ((isPolynomialFunction_unit_iff (g := fun n : ℤ ↦ p.eval (n : K))).mpr
    ⟨p, fun _ ↦ rfl⟩).isQuasiPolynomial hN

/-- The quasi-polynomials of period `1` are the polynomials. -/
theorem isQuasiPolynomial₁_one_iff {f : ℤ → K} :
    IsQuasiPolynomial₁ 1 f ↔ ∃ p : K[X], ∀ n : ℤ, f n = p.eval (n : K) := by
  rw [IsQuasiPolynomial₁, isQuasiPolynomial_one_iff, isPolynomialFunction_unit_iff]

/-- Restricting a quasi-polynomial of period `N` on `ℤ^σ` to a line `n ↦ n • v + w` gives a
univariate quasi-polynomial of period `N`. With `w = 0` this is the dilation `n ↦ f (n • v)`. -/
theorem IsQuasiPolynomial.isQuasiPolynomial₁_comp_smul_add {N : ℕ} {f : (σ → ℤ) → K}
    (hf : IsQuasiPolynomial N f) (v w : σ → ℤ) :
    IsQuasiPolynomial₁ N fun n ↦ f (n • v + w) := by
  refine hf.comp (φ := fun x : Unit → ℤ ↦ x () • v + w) hf.1 fun r ↦
    ⟨fun y ↦ y () • v, fun y ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
    abel
  · simpa [mul_comm] using (IsPolynomialFunction.coord (K := K) ()).const_mul (v j : K)

end CommRing

section Field

variable [Field K] [CharZero K]

/-- Two polynomials over a field of characteristic zero that agree along an arithmetic
progression `r + N * m`, `m : ℕ`, with `N > 0` are equal. -/
theorem Polynomial.eq_of_eval_add_mul_eq {p q : K[X]} {r : ℤ} {N : ℕ} (hN : 0 < N)
    (h : ∀ m : ℕ, p.eval ((r + N * m : ℤ) : K) = q.eval ((r + N * m : ℤ) : K)) : p = q := by
  refine eq_of_infinite_eval_eq p q (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun m : ℕ ↦ ((r + N * m : ℤ) : K)) fun m₁ m₂ hm ↦ ?_))
  · rintro _ ⟨m, rfl⟩
    exact h m
  · have h₁ : (r + N * m₁ : ℤ) = r + N * m₂ := Int.cast_injective hm
    have h₂ : ((N : ℤ)) * m₁ = N * m₂ := by linarith
    exact_mod_cast mul_left_cancel₀ (by positivity) h₂

namespace IsQuasiPolynomial₁

variable {N : ℕ} {f : ℤ → K}

/-- On every residue class, a univariate quasi-polynomial is a polynomial in `n`. -/
theorem exists_constituent (hf : IsQuasiPolynomial₁ N f) (r : ℤ) :
    ∃ p : K[X], ∀ n : ℤ, n ≡ r [ZMOD N] → f n = p.eval (n : K) := by
  obtain ⟨hN, hf⟩ := isQuasiPolynomial₁_iff.mp hf
  obtain ⟨p, hp⟩ := hf r
  have hN' : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨p.comp (C (N : K)⁻¹ * (X - C (r : K))), fun n hn ↦ ?_⟩
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hn.symm)
  rw [show n = r + N * k by linarith, hp k]
  simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_X]
  congr 1
  push_cast
  field_simp
  ring

/-- The *constituent* of `f` at `r`: the polynomial that agrees with `f` on `r + Nℤ`. -/
noncomputable def constituent (hf : IsQuasiPolynomial₁ N f) (r : ℤ) : K[X] :=
  (hf.exists_constituent r).choose

theorem eval_constituent (hf : IsQuasiPolynomial₁ N f) {r n : ℤ} (h : n ≡ r [ZMOD N]) :
    (hf.constituent r).eval (n : K) = f n :=
  ((hf.exists_constituent r).choose_spec n h).symm

/-- The constituent is the only polynomial that agrees with `f` on the residue class. -/
theorem eq_constituent (hf : IsQuasiPolynomial₁ N f) {r : ℤ} {p : K[X]}
    (hp : ∀ m : ℕ, f (r + N * m) = p.eval ((r + N * m : ℤ) : K)) : p = hf.constituent r :=
  Polynomial.eq_of_eval_add_mul_eq hf.1 fun m ↦ by
    rw [← hp, hf.eval_constituent]
    exact (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩)

theorem constituent_eq_of_modEq (hf : IsQuasiPolynomial₁ N f) {r r' : ℤ}
    (h : r ≡ r' [ZMOD N]) : hf.constituent r = hf.constituent r' :=
  hf.eq_constituent fun m ↦ (hf.eval_constituent
    ((Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩ : (r' + N * m : ℤ) ≡ r' [ZMOD N]).trans h.symm)).symm

theorem natDegree_constituent_eq_of_modEq (hf : IsQuasiPolynomial₁ N f) {r r' : ℤ}
    (h : r ≡ r' [ZMOD N]) : (hf.constituent r).natDegree = (hf.constituent r').natDegree := by
  rw [hf.constituent_eq_of_modEq h]

/-- **Period collapse.** A univariate quasi-polynomial that agrees with a polynomial `p` for all
large `n` agrees with `p` everywhere. -/
theorem eq_poly_of_eventuallyEq (hf : IsQuasiPolynomial₁ N f) {p : K[X]}
    (h : ∀ᶠ n in Filter.atTop, f n = p.eval (n : K)) (n : ℤ) : f n = p.eval (n : K) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h
  have hN : (1 : ℤ) ≤ N := by exact_mod_cast hf.1
  set k := (n₀ - n).toNat
  have hk : n₀ - n ≤ k := Int.self_le_toNat _
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hc : p = hf.constituent (n + N * k) := by
    refine hf.eq_constituent fun m ↦ hn₀ _ ?_
    have : (0 : ℤ) ≤ N * m := by positivity
    nlinarith
  rw [hf.constituent_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)] at hc
  rw [hc, hf.eval_constituent Int.ModEq.rfl]

/-- Period collapse for a function that agrees with a quasi-polynomial only for `n ≥ n₀`, such as
an Ehrhart function for `n ≥ 1`: if it is eventually a polynomial `p`, it equals `p` for every
`n ≥ n₀`. -/
theorem eq_poly_of_eventuallyEq_of_eq {g : ℤ → K} (hg : IsQuasiPolynomial₁ N g) {n₀ : ℤ}
    (hfg : ∀ n, n₀ ≤ n → f n = g n) {p : K[X]}
    (h : ∀ᶠ n in Filter.atTop, f n = p.eval (n : K)) {n : ℤ} (hn : n₀ ≤ n) :
    f n = p.eval (n : K) := by
  rw [hfg n hn]
  refine hg.eq_poly_of_eventuallyEq ?_ n
  filter_upwards [h, Filter.eventually_ge_atTop n₀] with m hm hm₀
  rw [← hfg m hm₀, hm]

/-- All constituents of a quasi-polynomial that is eventually the polynomial `p` are `p`. -/
theorem constituent_eq_of_eventuallyEq (hf : IsQuasiPolynomial₁ N f) {p : K[X]}
    (h : ∀ᶠ n in Filter.atTop, f n = p.eval (n : K)) (r : ℤ) : hf.constituent r = p :=
  (hf.eq_constituent fun _ ↦ hf.eq_poly_of_eventuallyEq h _).symm

end IsQuasiPolynomial₁

end Field
