/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.QuasiPolynomial.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Floors of affine forms are quasi-linear

For `a : σ → ℤ`, `b : ℤ` and `c > 0`, the function `x ↦ ⌊(a ⬝ᵥ x + b) / c⌋` is a
quasi-polynomial of period `c`: on the class `r + c ℤ^σ` it equals the integer affine function
`⌊(a ⬝ᵥ r + b) / c⌋ + a ⬝ᵥ y` of `x = r + c • y`. Substituting such floors into a
quasi-polynomial of period `N` gives a quasi-polynomial of period `c * N`. This is how the bounds
`⌊upper⌋` and `⌈lower⌉ - 1` enter when a variable is eliminated from a lattice-point sum
(`FORMALIZATION_PLAN.md`, Section 3.8).

Floors are written with integer division: `(n : ℤ) / (c : ℤ) = ⌊n / c⌋` for `c > 0`
(`Rat.floor_intCast_div_natCast`). A ceiling is a floor: `⌈n / c⌉ = (n + c - 1) / c`.

## Main declarations

* `ediv_dotProduct_add_smul`: the floor moves by an integer affine function along a class.
* `floor_div_isQuasiLinear`: `x ↦ ⌊(a ⬝ᵥ x + b) / c⌋` is quasi-polynomial of period `c` and
  integer affine on every class.
* `IsQuasiPolynomial.comp_ediv`: substitution of `y ↦ (A y + b) / c` (coordinatewise floors).
* `IsQuasiPolynomial.comp_update_ediv`: replacing one coordinate by a floor of an affine form.
-/

public section

variable {σ τ K : Type*}

/-- Along the class `r + (c * m) ℤ^σ`, the floor of an affine form divided by `c` moves by the
integer linear function `m * (a ⬝ᵥ y)`. -/
theorem ediv_dotProduct_add_smul [Fintype σ] (a : σ → ℤ) (b : ℤ) {c : ℕ} (hc : 0 < c)
    (m : ℤ) (r y : σ → ℤ) :
    (a ⬝ᵥ (r + ((c : ℤ) * m) • y) + b) / c = (a ⬝ᵥ r + b) / c + m * (a ⬝ᵥ y) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
    show a ⬝ᵥ r + (c : ℤ) * m * (a ⬝ᵥ y) + b = (a ⬝ᵥ r + b) + c * (m * (a ⬝ᵥ y)) by ring]
  exact Int.add_mul_ediv_left _ _ (by exact_mod_cast hc.ne')

section CommRing

variable [CommRing K]

/-- An integer linear form is a polynomial function. -/
theorem IsPolynomialFunction.intCast_dotProduct [Fintype σ] (a : σ → ℤ) :
    IsPolynomialFunction fun y : σ → ℤ ↦ ((a ⬝ᵥ y : ℤ) : K) := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  exact sum _ fun j _ ↦ (const _).mul (coord j)

/-- `x ↦ (a ⬝ᵥ x + b) / c` (integer division, that is the floor) is a quasi-polynomial of
period `c`. -/
theorem isQuasiPolynomial_ediv [Fintype σ] (a : σ → ℤ) (b : ℤ) {c : ℕ} (hc : 0 < c) :
    IsQuasiPolynomial c fun x : σ → ℤ ↦ (((a ⬝ᵥ x + b) / c : ℤ) : K) := by
  refine ⟨hc, fun r ↦ ?_⟩
  have h := fun y ↦ ediv_dotProduct_add_smul a b hc 1 r y
  simp only [mul_one, one_mul] at h
  simp only [h, Int.cast_add]
  exact (IsPolynomialFunction.const _).add (IsPolynomialFunction.intCast_dotProduct a)

/-- **Floors of affine forms are quasi-linear.** The function `x ↦ ⌊(a ⬝ᵥ x + b) / c⌋` is a
quasi-polynomial of period `c`, and on every class `r + c ℤ^σ` it is the integer affine function
`y ↦ ⌊(a ⬝ᵥ r + b) / c⌋ + a ⬝ᵥ y` of `x = r + c • y`. -/
theorem floor_div_isQuasiLinear [Fintype σ] (a : σ → ℤ) (b : ℤ) {c : ℕ} (hc : 0 < c) :
    IsQuasiPolynomial c (fun x : σ → ℤ ↦ ((⌊((a ⬝ᵥ x + b : ℤ) : ℚ) / c⌋ : ℤ) : K)) ∧
      ∀ r y : σ → ℤ, ⌊((a ⬝ᵥ (r + (c : ℤ) • y) + b : ℤ) : ℚ) / c⌋ =
        ⌊((a ⬝ᵥ r + b : ℤ) : ℚ) / c⌋ + a ⬝ᵥ y := by
  simp only [Rat.floor_intCast_div_natCast]
  refine ⟨isQuasiPolynomial_ediv a b hc, fun r y ↦ ?_⟩
  simpa using ediv_dotProduct_add_smul a b hc 1 r y

namespace IsQuasiPolynomial

variable {N : ℕ} {f : (σ → ℤ) → K}

/-- Substituting coordinatewise floors `y ↦ (A y + b) / c` of an integer affine map into a
quasi-polynomial of period `N` gives a quasi-polynomial of period `c * N`. -/
theorem comp_ediv [Fintype τ] (hf : IsQuasiPolynomial N f) (A : Matrix σ τ ℤ) (b : σ → ℤ)
    {c : ℕ} (hc : 0 < c) :
    IsQuasiPolynomial (c * N) fun y ↦ f fun i ↦ (A.mulVec y i + b i) / c := by
  refine hf.comp (Nat.mul_pos hc hf.1) fun r ↦ ⟨fun y ↦ A.mulVec y, fun y ↦ ?_, fun i ↦ ?_⟩
  · ext i
    have h := ediv_dotProduct_add_smul (A i) (b i) hc N r y
    simp only [Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    push_cast
    exact h
  · simpa using (IsPolynomialFunction.coord (K := K) i).comp_mulVec_add A 0

/-- Replacing the coordinate `i` by a floor `(a ⬝ᵥ x + b) / c` of an affine form turns a
quasi-polynomial of period `N` into one of period `c * N`. The form may involve `x i`. -/
theorem comp_update_ediv [Fintype σ] [DecidableEq σ] (hf : IsQuasiPolynomial N f) (i : σ)
    (a : σ → ℤ) (b : ℤ) {c : ℕ} (hc : 0 < c) :
    IsQuasiPolynomial (c * N) fun x ↦ f (Function.update x i ((a ⬝ᵥ x + b) / c)) := by
  refine hf.comp (Nat.mul_pos hc hf.1) fun r ↦
    ⟨fun y ↦ Function.update ((c : ℤ) • y) i (a ⬝ᵥ y), fun y ↦ ?_, fun j ↦ ?_⟩
  · ext j
    rcases eq_or_ne j i with rfl | hj
    · simpa using ediv_dotProduct_add_smul a b hc N r y
    · simp only [Function.update_of_ne hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  · rcases eq_or_ne j i with rfl | hj
    · simpa using IsPolynomialFunction.intCast_dotProduct (K := K) a
    · simpa [Function.update_of_ne hj] using
        (IsPolynomialFunction.coord (K := K) j).const_mul (c : K)

end IsQuasiPolynomial

end CommRing
