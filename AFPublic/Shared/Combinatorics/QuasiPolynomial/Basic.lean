/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial functions and quasi-polynomials on `ℤ^σ`

A function `f : (σ → ℤ) → K` is a *polynomial function* if it agrees on the lattice with the
evaluation of a multivariate polynomial with coefficients in `K`. It is a *quasi-polynomial of
period `N`* if on every residue class `r + Nℤ^σ` it is a polynomial function of the
coordinates `y` of `x = r + N • y`.

For a field of characteristic zero this is the usual notion (a polynomial in `y` is a
polynomial in `x = r + N • y`), and over rings such as `ℤ` it is the natural integral version:
`⌊x / 2⌋` is a quasi-polynomial of period `2` with integer coefficients.

## Main declarations

* `IsPolynomialFunction f`: `f` is the evaluation of a multivariate polynomial.
* `IsQuasiPolynomial N f`: `0 < N` and `f (r + N • y)` is a polynomial function of `y` for all
  `r`.
* Closure of both classes under `+`, `*`, `-`, scalars, finite sums and products.
* `IsQuasiPolynomial.of_dvd`: a period may be replaced by a positive multiple.
* `isQuasiPolynomial_iff_modEq`: over a field of characteristic zero, agreement with a
  polynomial in `x` on every residue class.
* `IsQuasiPolynomial.comp`: substitution of a map `φ` with
  `φ (r + M • y) = φ r + N • ψ y`, `ψ` polynomial. Special cases:
  `comp_mulVec_add` (integer affine substitution), `comp_reindex` (renaming variables),
  `comp_optionElim` (renaming and fixing variables), `comp_add` (translation).

The floor substitutions used to eliminate a variable are in
`Shared.Combinatorics.QuasiPolynomial.Floor`, antidifferences in
`Shared.Combinatorics.QuasiPolynomial.Antidifference`.
-/

@[expose] public section

open MvPolynomial

variable {σ τ K : Type*}

section CommRing

variable [CommRing K]

/-- A function `f : (σ → ℤ) → K` is a *polynomial function* if it is the evaluation of a
multivariate polynomial with coefficients in `K` at the integer points. -/
def IsPolynomialFunction (f : (σ → ℤ) → K) : Prop :=
  ∃ p : MvPolynomial σ K, ∀ x, f x = eval (fun i ↦ (x i : K)) p

namespace IsPolynomialFunction

theorem const (c : K) : IsPolynomialFunction fun _ : σ → ℤ ↦ c :=
  ⟨C c, fun _ ↦ by simp⟩

theorem coord (i : σ) : IsPolynomialFunction fun x : σ → ℤ ↦ (x i : K) :=
  ⟨X i, fun _ ↦ by simp⟩

theorem eval (p : MvPolynomial σ K) :
    IsPolynomialFunction fun x : σ → ℤ ↦ MvPolynomial.eval (fun i ↦ (x i : K)) p :=
  ⟨p, fun _ ↦ rfl⟩

variable {f g : (σ → ℤ) → K}

theorem add (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) :
    IsPolynomialFunction fun x ↦ f x + g x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x ↦ by simp [hp, hq]⟩

theorem mul (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) :
    IsPolynomialFunction fun x ↦ f x * g x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x ↦ by simp [hp, hq]⟩

theorem neg (hf : IsPolynomialFunction f) : IsPolynomialFunction fun x ↦ -f x := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun x ↦ by simp [hp]⟩

theorem sub (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) :
    IsPolynomialFunction fun x ↦ f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (c : K) (hf : IsPolynomialFunction f) :
    IsPolynomialFunction fun x ↦ c * f x :=
  (const c).mul hf

theorem pow (hf : IsPolynomialFunction f) (n : ℕ) : IsPolynomialFunction fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using const (σ := σ) (1 : K)
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (σ → ℤ) → K}
    (hf : ∀ j ∈ s, IsPolynomialFunction (f j)) :
    IsPolynomialFunction fun x ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (σ := σ) (0 : K)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun j hj ↦ hf j (by simp [hj]))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → (σ → ℤ) → K}
    (hf : ∀ j ∈ s, IsPolynomialFunction (f j)) :
    IsPolynomialFunction fun x ↦ ∏ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (σ := σ) (1 : K)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun j hj ↦ hf j (by simp [hj]))

/-- Induction principle for polynomial functions: a property of functions that holds for
constants and is preserved by sums and by multiplication with a coordinate holds for every
polynomial function. -/
theorem induction_on {motive : ((σ → ℤ) → K) → Prop} (hf : IsPolynomialFunction f)
    (const : ∀ c : K, motive fun _ ↦ c)
    (add : ∀ g h, motive g → motive h → motive fun x ↦ g x + h x)
    (mul_coord : ∀ g i, motive g → motive fun x ↦ g x * (x i : K)) : motive f := by
  obtain ⟨p, hp⟩ := hf
  obtain rfl : f = fun x ↦ MvPolynomial.eval (fun i ↦ (x i : K)) p := funext hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simpa using const a
  | add p q hp hq => simpa using add _ _ hp hq
  | mul_X p i hp => simpa using mul_coord _ i hp

/-- Evaluating a fixed polynomial at `K`-valued polynomial functions gives a polynomial
function. -/
theorem eval_comp (p : MvPolynomial σ K) {ψ : (τ → ℤ) → σ → K}
    (hψ : ∀ i, IsPolynomialFunction fun y ↦ ψ y i) :
    IsPolynomialFunction fun y ↦ MvPolynomial.eval (ψ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using const a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hψ i)

/-- Substituting polynomial functions into a polynomial function gives a polynomial
function. -/
theorem comp (hf : IsPolynomialFunction f) {ψ : (τ → ℤ) → σ → ℤ}
    (hψ : ∀ i, IsPolynomialFunction fun y ↦ (ψ y i : K)) :
    IsPolynomialFunction fun y ↦ f (ψ y) := by
  refine hf.induction_on (motive := fun g ↦ IsPolynomialFunction fun y ↦ g (ψ y))
    (fun c ↦ const c) (fun _ _ hg hh ↦ hg.add hh) (fun _ i hg ↦ hg.mul (hψ i))

/-- Integer affine substitution `y ↦ A y + b` preserves polynomial functions. -/
theorem comp_mulVec_add [Fintype τ] (hf : IsPolynomialFunction f) (A : Matrix σ τ ℤ)
    (b : σ → ℤ) : IsPolynomialFunction fun y ↦ f (A.mulVec y + b) := by
  refine hf.comp fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul]
  exact (sum _ fun j _ ↦ (const _).mul (coord j)).add (const _)

/-- The substitution `y ↦ r + m • y` preserves polynomial functions. -/
theorem comp_add_smul (hf : IsPolynomialFunction f) (r : σ → ℤ) (m : ℤ) :
    IsPolynomialFunction fun y ↦ f (r + m • y) := by
  refine hf.comp fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  exact (const _).add ((const _).mul (coord i))

/-- Translation preserves polynomial functions. -/
theorem comp_add (hf : IsPolynomialFunction f) (r : σ → ℤ) :
    IsPolynomialFunction fun y ↦ f (r + y) := by
  simpa using hf.comp_add_smul r 1

/-- Renaming (or identifying, or adding dummy) variables preserves polynomial functions. -/
theorem comp_reindex (hf : IsPolynomialFunction f) (e : σ → τ) :
    IsPolynomialFunction fun y : τ → ℤ ↦ f fun i ↦ y (e i) :=
  hf.comp fun i ↦ coord (e i)

end IsPolynomialFunction

/-- A function `f : (σ → ℤ) → K` is a *quasi-polynomial of period `N`* if `0 < N` and for every
`r : σ → ℤ` the function `y ↦ f (r + N • y)` is a polynomial function.

Only one residue `r` per class matters: `f (r + N • (z + y))` is a translate of
`f (r + N • y)`. -/
def IsQuasiPolynomial (N : ℕ) (f : (σ → ℤ) → K) : Prop :=
  0 < N ∧ ∀ r : σ → ℤ, IsPolynomialFunction fun y ↦ f (r + (N : ℤ) • y)

/-- A polynomial function is a quasi-polynomial of every positive period. -/
theorem IsPolynomialFunction.isQuasiPolynomial {f : (σ → ℤ) → K} (hf : IsPolynomialFunction f)
    {N : ℕ} (hN : 0 < N) : IsQuasiPolynomial N f :=
  ⟨hN, fun r ↦ hf.comp_add_smul r N⟩

theorem isQuasiPolynomial_one_iff {f : (σ → ℤ) → K} :
    IsQuasiPolynomial 1 f ↔ IsPolynomialFunction f := by
  refine ⟨fun hf ↦ by simpa using hf.2 0, fun hf ↦ hf.isQuasiPolynomial one_pos⟩

namespace IsQuasiPolynomial

variable {N M : ℕ} {f g : (σ → ℤ) → K}

theorem pos (hf : IsQuasiPolynomial N f) : 0 < N := hf.1

theorem isPolynomialFunction (hf : IsQuasiPolynomial N f) (r : σ → ℤ) :
    IsPolynomialFunction fun y ↦ f (r + (N : ℤ) • y) := hf.2 r

theorem const (c : K) (hN : 0 < N) : IsQuasiPolynomial N fun _ : σ → ℤ ↦ c :=
  (IsPolynomialFunction.const c).isQuasiPolynomial hN

theorem coord (i : σ) (hN : 0 < N) : IsQuasiPolynomial N fun x : σ → ℤ ↦ (x i : K) :=
  (IsPolynomialFunction.coord i).isQuasiPolynomial hN

theorem add (hf : IsQuasiPolynomial N f) (hg : IsQuasiPolynomial N g) :
    IsQuasiPolynomial N fun x ↦ f x + g x :=
  ⟨hf.1, fun r ↦ (hf.2 r).add (hg.2 r)⟩

theorem mul (hf : IsQuasiPolynomial N f) (hg : IsQuasiPolynomial N g) :
    IsQuasiPolynomial N fun x ↦ f x * g x :=
  ⟨hf.1, fun r ↦ (hf.2 r).mul (hg.2 r)⟩

theorem neg (hf : IsQuasiPolynomial N f) : IsQuasiPolynomial N fun x ↦ -f x :=
  ⟨hf.1, fun r ↦ (hf.2 r).neg⟩

theorem sub (hf : IsQuasiPolynomial N f) (hg : IsQuasiPolynomial N g) :
    IsQuasiPolynomial N fun x ↦ f x - g x :=
  ⟨hf.1, fun r ↦ (hf.2 r).sub (hg.2 r)⟩

theorem const_mul (c : K) (hf : IsQuasiPolynomial N f) :
    IsQuasiPolynomial N fun x ↦ c * f x :=
  ⟨hf.1, fun r ↦ (hf.2 r).const_mul c⟩

theorem pow (hf : IsQuasiPolynomial N f) (n : ℕ) : IsQuasiPolynomial N fun x ↦ f x ^ n :=
  ⟨hf.1, fun r ↦ (hf.2 r).pow n⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (σ → ℤ) → K} (hN : 0 < N)
    (hf : ∀ j ∈ s, IsQuasiPolynomial N (f j)) :
    IsQuasiPolynomial N fun x ↦ ∑ j ∈ s, f j x :=
  ⟨hN, fun r ↦ IsPolynomialFunction.sum s fun j hj ↦ (hf j hj).2 r⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → (σ → ℤ) → K} (hN : 0 < N)
    (hf : ∀ j ∈ s, IsQuasiPolynomial N (f j)) :
    IsQuasiPolynomial N fun x ↦ ∏ j ∈ s, f j x :=
  ⟨hN, fun r ↦ IsPolynomialFunction.prod s fun j hj ↦ (hf j hj).2 r⟩

/-- General substitution rule. Let `f` be a quasi-polynomial of period `N` and `φ` a map such
that on every residue class modulo `M` it moves by `N` times a polynomial map:
`φ (r + M • y) = φ r + N • ψ y`. Then `f ∘ φ` is a quasi-polynomial of period `M`. -/
theorem comp (hf : IsQuasiPolynomial N f) {φ : (τ → ℤ) → σ → ℤ} (hM : 0 < M)
    (hφ : ∀ r, ∃ ψ : (τ → ℤ) → σ → ℤ, (∀ y, φ (r + (M : ℤ) • y) = φ r + (N : ℤ) • ψ y) ∧
      ∀ i, IsPolynomialFunction fun y ↦ (ψ y i : K)) :
    IsQuasiPolynomial M fun y ↦ f (φ y) := by
  refine ⟨hM, fun r ↦ ?_⟩
  obtain ⟨ψ, hψ, hpoly⟩ := hφ r
  simp only [hψ]
  exact (hf.2 (φ r)).comp hpoly

/-- A period may be replaced by any positive multiple. -/
theorem of_dvd (hf : IsQuasiPolynomial N f) (hNM : N ∣ M) (hM : 0 < M) :
    IsQuasiPolynomial M f := by
  obtain ⟨k, rfl⟩ := hNM
  refine hf.comp (φ := fun y ↦ y) hM fun r ↦ ⟨fun y ↦ (k : ℤ) • y, fun y ↦ ?_, fun i ↦ ?_⟩
  · ext i
    simp [mul_assoc]
  · simpa using (IsPolynomialFunction.coord (K := K) i).const_mul (k : K)

theorem mul_left (hf : IsQuasiPolynomial N f) {m : ℕ} (hm : 0 < m) :
    IsQuasiPolynomial (m * N) f :=
  hf.of_dvd (dvd_mul_left N m) (Nat.mul_pos hm hf.1)

theorem mul_right (hf : IsQuasiPolynomial N f) {m : ℕ} (hm : 0 < m) :
    IsQuasiPolynomial (N * m) f :=
  hf.of_dvd (dvd_mul_right N m) (Nat.mul_pos hf.1 hm)

/-- Integer affine substitution `y ↦ A y + b` preserves quasi-polynomials and their period. -/
theorem comp_mulVec_add [Fintype τ] (hf : IsQuasiPolynomial N f) (A : Matrix σ τ ℤ)
    (b : σ → ℤ) : IsQuasiPolynomial N fun y ↦ f (A.mulVec y + b) := by
  refine hf.comp hf.1 fun r ↦ ⟨fun y ↦ A.mulVec y, fun y ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  · simpa using (IsPolynomialFunction.coord (K := K) i).comp_mulVec_add A 0

/-- Renaming (or identifying, or adding dummy) variables preserves quasi-polynomials. -/
theorem comp_reindex (hf : IsQuasiPolynomial N f) (e : σ → τ) :
    IsQuasiPolynomial N fun y : τ → ℤ ↦ f fun i ↦ y (e i) :=
  hf.comp hf.1 fun _ ↦
    ⟨fun y i ↦ y (e i), fun _ ↦ by ext; simp, fun i ↦ IsPolynomialFunction.coord _⟩

/-- Translation preserves quasi-polynomials. -/
theorem comp_add (hf : IsQuasiPolynomial N f) (b : σ → ℤ) :
    IsQuasiPolynomial N fun y ↦ f (y + b) :=
  hf.comp hf.1 fun _ ↦ ⟨fun y ↦ y, fun y ↦ by abel, fun i ↦ IsPolynomialFunction.coord i⟩

/-- Substituting for each variable either a variable or a constant preserves quasi-polynomials.
For example, `e = some ∘ g` renames variables and `e i = none` fixes `x i = b i`. -/
theorem comp_optionElim (hf : IsQuasiPolynomial N f) (e : σ → Option τ) (b : σ → ℤ) :
    IsQuasiPolynomial N fun y : τ → ℤ ↦ f fun i ↦ (e i).elim (b i) y := by
  refine hf.comp hf.1 fun r ↦ ⟨fun y i ↦ (e i).elim 0 y, fun y ↦ ?_, fun i ↦ ?_⟩
  · ext i
    rcases h : e i with _ | j <;> simp [h]
  · rcases h : e i with _ | j
    · simpa [h] using IsPolynomialFunction.const (σ := τ) (0 : K)
    · simpa [h] using IsPolynomialFunction.coord (K := K) j

end IsQuasiPolynomial

end CommRing

section Field

variable [Field K] [CharZero K]

/-- Over a field of characteristic zero, `IsQuasiPolynomial N f` is the classical notion: on
every residue class modulo `N`, `f` agrees with a polynomial in `x`. -/
theorem isQuasiPolynomial_iff_modEq {N : ℕ} {f : (σ → ℤ) → K} :
    IsQuasiPolynomial N f ↔ 0 < N ∧ ∀ r : σ → ℤ, ∃ p : MvPolynomial σ K,
      ∀ x, (∀ i, x i ≡ r i [ZMOD N]) → f x = MvPolynomial.eval (fun i ↦ (x i : K)) p := by
  refine ⟨fun hf ↦ ⟨hf.1, fun r ↦ ?_⟩, fun ⟨hN, hf⟩ ↦ ⟨hN, fun r ↦ ?_⟩⟩
  · have hN : (N : K) ≠ 0 := by exact_mod_cast hf.1.ne'
    obtain ⟨p, hp⟩ := hf.2 r
    obtain ⟨q, hq⟩ := IsPolynomialFunction.eval_comp (K := K) p
      (ψ := fun (x : σ → ℤ) i ↦ (N : K)⁻¹ * ((x i : K) - r i)) fun i ↦
        ((IsPolynomialFunction.coord i).sub (IsPolynomialFunction.const _)).const_mul _
    refine ⟨q, fun x hx ↦ ?_⟩
    choose k hk using fun i ↦ (Int.modEq_iff_dvd.mp (hx i).symm)
    have hx' : x = r + (N : ℤ) • k := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hk i]
    have hfx : f x = MvPolynomial.eval (fun i ↦ (k i : K)) p := by
      rw [hx']
      exact hp k
    rw [hfx, ← hq x]
    refine congrArg (fun g ↦ MvPolynomial.eval g p) (funext fun i ↦ ?_)
    rw [eq_inv_mul_iff_mul_eq₀ hN]
    exact_mod_cast (hk i).symm
  · obtain ⟨p, hp⟩ := hf r
    have h : ∀ y : σ → ℤ, f (r + (N : ℤ) • y) =
        MvPolynomial.eval (fun i ↦ ((r + (N : ℤ) • y) i : K)) p := fun y ↦
      hp _ fun i ↦ Int.modEq_iff_dvd.mpr ⟨-y i, by simp⟩
    simp only [h]
    exact (IsPolynomialFunction.eval p).comp_add_smul r N

end Field
