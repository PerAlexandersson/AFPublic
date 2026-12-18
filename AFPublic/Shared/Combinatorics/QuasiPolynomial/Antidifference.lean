/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Order.SuccPred.Int
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import AFPublic.Shared.Combinatorics.QuasiPolynomial.Floor
public import AFPublic.Shared.Combinatorics.QuasiPolynomial.Basic

/-!
# Antidifferences of quasi-polynomials

Over a field of characteristic zero, every quasi-polynomial `f` of period `N` on `ℤ^σ` has an
antidifference `F` of the same period in any direction `i`:
`F x - F (x - eᵢ) = f x`. Hence a sum of `f` over an interval in the coordinate `i` is a
difference of two values of `F`, and substituting floors of affine forms for the endpoints keeps
it quasi-polynomial. This is the elimination step of the Ehrhart library
(`FORMALIZATION_PLAN.md`, Section 3.8): a sum over a variable bounded by
`⌈lower⌉ ≤ xᵢ ≤ ⌊upper⌋` becomes `W ⌊upper⌋ - W (⌈lower⌉ - 1)`.

## Main declarations

* `Polynomial.exists_eval_sub_eval_sub_one_eq_pow`: Faulhaber, from Bernoulli polynomials.
* `IsPolynomialFunction.exists_antidifference`: antidifference of a polynomial function.
* `IsQuasiPolynomial.exists_antidifference`: antidifference of a quasi-polynomial, same period.
* `sum_Icc_update_eq_sub`: summing over an interval in one coordinate telescopes.
* `IsQuasiPolynomial.exists_sum_Icc_ediv`: summing a quasi-polynomial over one coordinate
  between floors of affine forms gives a quasi-polynomial wherever the interval is not
  "negative" (`lower ≤ upper + 1`).
-/

public section

open Finset Function

variable {σ K : Type*}

/-- Faulhaber's formula in difference form: for every `k` there is a rational polynomial `P`
with `P t - P (t - 1) = t ^ k`, namely `B_{k+1}(1 + X) / (k + 1)` for the Bernoulli
polynomial `B_{k+1}`. -/
theorem Polynomial.exists_eval_sub_eval_sub_one_eq_pow (k : ℕ) :
    ∃ P : Polynomial ℚ, ∀ t : ℚ, P.eval t - P.eval (t - 1) = t ^ k := by
  refine ⟨Polynomial.C ((k + 1 : ℚ)⁻¹) * (Polynomial.bernoulli (k + 1)).comp (1 + Polynomial.X),
    fun t ↦ ?_⟩
  have h := Polynomial.bernoulli_eval_one_add (k + 1) t
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  rw [show (1 : ℚ) + (t - 1) = t by ring, h]
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

section Field

variable [Field K] [CharZero K]

/-- A rational polynomial in one coordinate, cast to `K`, is a polynomial function. -/
theorem IsPolynomialFunction.ratCast_eval_coord (P : Polynomial ℚ) (i : σ) :
    IsPolynomialFunction fun x : σ → ℤ ↦ ((P.eval (x i : ℚ) : ℚ) : K) := by
  simp only [Polynomial.eval_eq_sum_range, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_intCast]
  exact IsPolynomialFunction.sum _ fun n _ ↦
    (IsPolynomialFunction.const _).mul ((IsPolynomialFunction.coord i).pow n)

/-- Every polynomial function has an antidifference in the direction `i` that is again a
polynomial function. -/
theorem IsPolynomialFunction.exists_antidifference [DecidableEq σ] {f : (σ → ℤ) → K}
    (hf : IsPolynomialFunction f) (i : σ) :
    ∃ F, IsPolynomialFunction F ∧ ∀ x, F x - F (update x i (x i - 1)) = f x := by
  suffices h : ∀ k : ℕ, ∃ F, IsPolynomialFunction F ∧
      ∀ x, F x - F (update x i (x i - 1)) = (x i : K) ^ k * f x by
    simpa using h 0
  refine hf.induction_on (motive := fun g ↦ ∀ k : ℕ, ∃ F, IsPolynomialFunction F ∧
      ∀ x, F x - F (update x i (x i - 1)) = (x i : K) ^ k * g x) ?_ ?_ ?_
  · intro c k
    obtain ⟨P, hP⟩ := Polynomial.exists_eval_sub_eval_sub_one_eq_pow k
    refine ⟨fun x ↦ c * ((P.eval (x i : ℚ) : ℚ) : K),
      (IsPolynomialFunction.ratCast_eval_coord P i).const_mul c, fun x ↦ ?_⟩
    have h := congrArg (fun q : ℚ ↦ (q : K)) (hP (x i))
    simp only [update_self, Int.cast_sub, Int.cast_one] at h ⊢
    push_cast at h
    rw [← mul_sub, h]
    ring
  · intro g h hg hh k
    obtain ⟨G, hG, hGd⟩ := hg k
    obtain ⟨H, hH, hHd⟩ := hh k
    refine ⟨fun x ↦ G x + H x, hG.add hH, fun x ↦ ?_⟩
    rw [mul_add, ← hGd x, ← hHd x]
    ring
  · intro g j hg k
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨G, hG, hGd⟩ := hg (k + 1)
      exact ⟨G, hG, fun x ↦ by rw [hGd x]; ring⟩
    · obtain ⟨G, hG, hGd⟩ := hg k
      refine ⟨fun x ↦ G x * (x j : K), hG.mul (IsPolynomialFunction.coord j), fun x ↦ ?_⟩
      simp only [update_of_ne hj]
      rw [← sub_mul, hGd x]
      ring

private lemma update_comp_update {τ : Type*} [DecidableEq σ] (g : ℤ → τ) (x : σ → ℤ) (i : σ)
    (v : ℤ) (w : τ) :
    update (fun j ↦ g (update x i v j)) i w = update (fun j ↦ g (x j)) i w := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [update_of_ne hj]

private lemma ediv_eq_of_le_of_lt {a b q : ℤ} (hb : 0 < b) (h₁ : b * q ≤ a) (h₂ : a < b * q + b) :
    a / b = q :=
  ((Int.ediv_emod_unique hb).mpr ⟨sub_add_cancel a (b * q), sub_nonneg.mpr h₁, by linarith⟩).1

/-- For `0 ≤ s < N` with `s ≢ a (mod N)`, the floors `⌊(a - s) / N⌋` and `⌊(a - 1 - s) / N⌋`
agree. -/
private lemma ediv_sub_eq_ediv_sub_one_sub {N a s : ℤ} (hN : 0 < N) (hs₀ : 0 ≤ s) (hsN : s < N)
    (hs : s ≠ a % N) : (a - s) / N = (a - 1 - s) / N := by
  have hm := Int.emod_add_mul_ediv a N
  have hm₀ := Int.emod_nonneg a hN.ne'
  have hmN := Int.emod_lt_of_pos a hN
  set m := a % N
  set q := a / N
  rcases lt_or_gt_of_ne hs with h | h
  · rw [ediv_eq_of_le_of_lt hN (q := q) (by linarith) (by linarith),
      ediv_eq_of_le_of_lt hN (q := q) (by linarith) (by linarith)]
  · have e : N * (q - 1) = N * q - N := by ring
    rw [ediv_eq_of_le_of_lt hN (q := q - 1) (by linarith) (by linarith),
      ediv_eq_of_le_of_lt hN (q := q - 1) (by linarith) (by linarith)]

/-- **Antidifference of a quasi-polynomial.** A quasi-polynomial of period `N` has an
antidifference of the same period in every direction `i`: `F x - F (x - eᵢ) = f x`. -/
theorem IsQuasiPolynomial.exists_antidifference [DecidableEq σ] {N : ℕ} {f : (σ → ℤ) → K}
    (hf : IsQuasiPolynomial N f) (i : σ) :
    ∃ F, IsQuasiPolynomial N F ∧ ∀ x, F x - F (update x i (x i - 1)) = f x := by
  have hN : (0 : ℤ) < N := by exact_mod_cast hf.1
  have hN' : (N : ℤ) ≠ 0 := hN.ne'
  choose H hH hHd using fun r ↦ (hf.2 r).exists_antidifference i
  -- On the class of `r` with `rᵢ ≡ s`, `F` is the sum of `f` over `xᵢ ≡ s`, up to `x`.
  refine ⟨fun x ↦ ∑ s ∈ range N, H (update (fun j ↦ x j % N) i s)
    (update (fun j ↦ x j / N) i ((x i - s) / N)), ⟨hf.1, fun r ↦ ?_⟩, fun x ↦ ?_⟩
  · refine IsPolynomialFunction.sum _ fun s _ ↦ ?_
    have e₁ : ∀ y : σ → ℤ, update (fun j ↦ (r + (N : ℤ) • y) j % N) i (s : ℤ) =
        update (fun j ↦ r j % N) i s := fun y ↦ by
      congr 1
      ext j
      simp [mul_comm (N : ℤ)]
    have e₂ : ∀ y : σ → ℤ, update (fun j ↦ (r + (N : ℤ) • y) j / N) i
        (((r + (N : ℤ) • y) i - s) / N) = update (fun j ↦ r j / N) i ((r i - s) / N) + y :=
      fun y ↦ by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp only [update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [show r j + N * y j - s = r j - s + N * y j by ring, Int.add_mul_ediv_left _ _ hN']
        · simp only [update_of_ne hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Int.add_mul_ediv_left _ _ hN']
    simp only [e₁, e₂]
    exact (hH _).comp_add _
  · simp only [update_self, update_comp_update (fun t ↦ t % (N : ℤ)),
      update_comp_update (fun t ↦ t / (N : ℤ)), ← sum_sub_distrib]
    have hm₀ := Int.emod_nonneg (x i) hN'
    have hmN := Int.emod_lt_of_pos (x i) hN
    have hs₀ : ((x i % N).toNat : ℤ) = x i % N := Int.toNat_of_nonneg hm₀
    rw [sum_eq_single_of_mem (x i % N).toNat (by simp; lia)]
    · set z : σ → ℤ := fun j ↦ x j / N
      have hm := Int.emod_add_mul_ediv (x i) N
      have e : (N : ℤ) * (x i / N - 1) = N * (x i / N) - N := by ring
      have hq : (x i - (x i % N).toNat) / N = x i / N := by
        rw [hs₀]
        exact ediv_eq_of_le_of_lt hN (by linarith) (by linarith)
      have hq' : (x i - 1 - (x i % N).toNat) / N = x i / N - 1 := by
        rw [hs₀]
        exact ediv_eq_of_le_of_lt hN (by linarith) (by linarith)
      rw [hq, hq']
      have := hHd (update (fun j ↦ x j % N) i ((x i % N).toNat : ℤ)) (update z i (x i / N))
      simp only [update_self, update_idem] at this
      rw [this]
      congr 1
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.add_apply, Pi.smul_apply, update_self, smul_eq_mul, hs₀]
        exact Int.emod_add_mul_ediv _ _
      · simp only [Pi.add_apply, Pi.smul_apply, update_of_ne hj, smul_eq_mul, z]
        exact Int.emod_add_mul_ediv _ _
    · intro s hs hne
      rw [ediv_sub_eq_ediv_sub_one_sub hN (Int.natCast_nonneg s) (by simpa using hs)
        (fun h ↦ hne (by rw [← h, Int.toNat_natCast])), sub_self]

end Field

/-- Summing over an interval in the coordinate `i` telescopes against an antidifference. -/
theorem sum_Icc_update_eq_sub [AddCommGroup K] [DecidableEq σ] {f F : (σ → ℤ) → K} {i : σ}
    (hF : ∀ x, F x - F (update x i (x i - 1)) = f x) (x : σ → ℤ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ t ∈ Icc a b, f (update x i t) = F (update x i b) - F (update x i (a - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a - 1 + k := ⟨(b - (a - 1)).toNat, by lia⟩
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a - 1 + ((k + 1 : ℕ) : ℤ) = a - 1 + k + 1 by push_cast; ring,
      ← insert_Icc_right_eq_Icc_add_one (by lia), sum_insert (by simp), ih, ← hF]
    simp only [update_self, update_idem, add_sub_cancel_right]
    abel

section Field

variable [Field K] [CharZero K]

/-- **Elimination of one variable.** Let `f` be a quasi-polynomial of period `N`. Summing
`f` over the coordinate `i` between the floors `⌊(a ⬝ᵥ x + b) / c⌋` and
`⌊(a' ⬝ᵥ x + b') / c'⌋` of two affine forms gives a quasi-polynomial of period `c * c' * N`,
wherever the lower bound is at most the upper bound plus one.

A lower bound `⌈(a ⬝ᵥ x + b) / c⌉` is the floor `⌊(a ⬝ᵥ x + b + c - 1) / c⌋`. -/
theorem IsQuasiPolynomial.exists_sum_Icc_ediv [Fintype σ] [DecidableEq σ] {N : ℕ}
    {f : (σ → ℤ) → K} (hf : IsQuasiPolynomial N f) (i : σ) (a : σ → ℤ) (b : ℤ) {c : ℕ}
    (hc : 0 < c) (a' : σ → ℤ) (b' : ℤ) {c' : ℕ} (hc' : 0 < c') :
    ∃ F, IsQuasiPolynomial (c * c' * N) F ∧
      ∀ x, (a ⬝ᵥ x + b) / c ≤ (a' ⬝ᵥ x + b') / c' + 1 →
        ∑ t ∈ Icc ((a ⬝ᵥ x + b) / c) ((a' ⬝ᵥ x + b') / c'), f (update x i t) = F x := by
  obtain ⟨W, hW, hWd⟩ := hf.exists_antidifference i
  have hpos : 0 < c * c' * N := Nat.mul_pos (Nat.mul_pos hc hc') hf.1
  refine ⟨fun x ↦ W (update x i ((a' ⬝ᵥ x + b') / c')) -
      W (update x i ((a ⬝ᵥ x + (b - c)) / c)), ?_, fun x hx ↦ ?_⟩
  · exact ((hW.comp_update_ediv i a' b' hc').of_dvd ⟨c, by ring⟩ hpos).sub
      ((hW.comp_update_ediv i a (b - c) hc).of_dvd ⟨c', by ring⟩ hpos)
  · have h : (a ⬝ᵥ x + (b - c)) / (c : ℤ) = (a ⬝ᵥ x + b) / c - 1 := by
      rw [show a ⬝ᵥ x + (b - c) = a ⬝ᵥ x + b + c * (-1) by ring,
        Int.add_mul_ediv_left _ _ (by exact_mod_cast hc.ne')]
      ring
    rw [sum_Icc_update_eq_sub hWd x hx]
    beta_reduce
    rw [h]

end Field
