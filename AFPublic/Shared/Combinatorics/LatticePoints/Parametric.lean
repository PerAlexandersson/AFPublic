/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.QuasiPolynomial.Univariate
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.QuasiPolynomial.Antidifference

/-!
# Parametric lattice-point sums are quasi-polynomials

Let `S` be a finite system of homogeneous integer linear conditions `0 ≤ ℓ ⬝ᵥ x` or `0 < ℓ ⬝ᵥ x`
on `ℤ^ι`, and let `p : ι` be a distinguished *parameter* coordinate. For `n : ℤ` the
*solutions* are the integer points `x` with `x p = n` satisfying all conditions. If the
rational solutions with `x p = 1` are bounded, then for every quasi-polynomial weight `w` the
sum `∑ x ∈ solutions S p n, w x` agrees for all `n ≥ 1` with a univariate quasi-polynomial.
The dilates `nP` of a rational polytope `P = {y : A y ≤ b}` are the special case `p = none` on
`Option M` with conditions `n b - A y ≥ 0` (`Shared.Combinatorics.LatticePoints.Ehrhart`).

## Proof: elimination of one variable

There are no vertices, triangulations or generating functions. A box condition
`|x v| ≤ B x p` is added for every non-parameter coordinate; boxes stay part of the system.
To eliminate a coordinate `i`, every condition is a lower bound on `x i` (positive coefficient),
an upper bound (negative coefficient), or free of `x i`. On the line `t ↦ update x i t` a
condition holds exactly for `t ≥ α` or `t ≤ β`, where the integer bounds are floors of affine
forms. The sum over `t` is split according to which lower bound `j` and which upper bound `k`
are active: `j` is the largest of the rational bounds `-ℓ_c(x) / c_i` (ties broken by
strictness and an arbitrary injective label), `k` the smallest. "Active" and the compatibility
of `j` and `k` are again homogeneous conditions (Fourier–Motzkin combinations, weak or strict),
and on each case the inner sum is `W(β) - W(α - 1)` for an antidifference `W` of `w`
(`IsQuasiPolynomial.exists_sum_Icc_ediv`). So the case sums are of the same kind with one
variable fewer. With no variable left, a homogeneous condition `0 ≤ c n` is constant for
`n ≥ 1`; this is why the result holds for every `n ≥ 1` and not only eventually.

## Main declarations

* `Parametric.Cond`: a homogeneous integer linear condition, weak or strict; `Cond.Sat`.
* `Parametric.solutions S p n`: integer solutions with parameter value `n`.
* `Parametric.finite_solutions`: they are finite for `n ≥ 1`.
* `Parametric.sum_isQuasiPolynomial`: the weighted sum is a quasi-polynomial for `n ≥ 1`.
* `Parametric.ncard_isQuasiPolynomial`: in particular the number of solutions.
-/

@[expose] public section

open Finset Function

namespace Parametric

/-- A homogeneous integer linear condition on vectors indexed by `ι`: `0 ≤ form ⬝ᵥ x`, or
`0 < form ⬝ᵥ x` if `strict`. -/
structure Cond (ι : Type*) where
  /-- The integer linear form. -/
  form : ι → ℤ
  /-- Whether the inequality is strict. -/
  strict : Bool

namespace Cond

variable {ι : Type*} [Fintype ι]

instance [DecidableEq ι] : DecidableEq (Cond ι) := fun a b ↦
  decidable_of_iff (a.form = b.form ∧ a.strict = b.strict) (by cases a; cases b; simp)

/-- The value of the linear form of `c` at `x`, computed in the ring `R`. -/
def eval {R : Type*} [Ring R] (c : Cond ι) (x : ι → R) : R :=
  (fun i ↦ (c.form i : R)) ⬝ᵥ x

/-- The condition `c` holds at `x`: `0 ≤ ℓ ⬝ᵥ x`, or `0 < ℓ ⬝ᵥ x` if `c` is strict. -/
def Sat {R : Type*} [Ring R] [LinearOrder R] (c : Cond ι) (x : ι → R) : Prop :=
  if c.strict then 0 < c.eval x else 0 ≤ c.eval x

/-- The integer lower bound of a condition: `1` if strict, `0` if weak. On integer points
`c.Sat x ↔ c.shift ≤ c.form ⬝ᵥ x`. -/
def shift (c : Cond ι) : ℤ := if c.strict then 1 else 0

theorem eval_int (c : Cond ι) (x : ι → ℤ) : c.eval x = c.form ⬝ᵥ x := by
  simp [eval]

theorem sat_iff_int (c : Cond ι) (x : ι → ℤ) : c.Sat x ↔ c.shift ≤ c.form ⬝ᵥ x := by
  rw [Sat, shift, eval_int]
  split_ifs <;> constructor <;> intro h <;> lia

instance (c : Cond ι) (x : ι → ℤ) : Decidable (c.Sat x) :=
  decidable_of_iff _ (sat_iff_int c x).symm

/-- Conditions are homogeneous: scaling by a positive factor does not change them. -/
theorem sat_smul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : Cond ι) {a : R} (ha : 0 < a) (x : ι → R) : c.Sat (a • x) ↔ c.Sat x := by
  have h : c.eval (a • x) = a * c.eval x := by
    simp [eval, dotProduct_smul]
  rw [Sat, Sat, h]
  split_ifs
  · exact mul_pos_iff_of_pos_left ha
  · exact mul_nonneg_iff_of_pos_left ha

/-- An integer point satisfies a condition if and only if its image in an ordered field
does. -/
theorem sat_intCast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : Cond ι) (x : ι → ℤ) : c.Sat (fun i ↦ (x i : K)) ↔ c.Sat x := by
  have h : c.eval (fun i ↦ (x i : K)) = ((c.form ⬝ᵥ x : ℤ) : K) := by
    simp [eval, dotProduct]
  rw [Sat, Sat, h, eval_int]
  split_ifs
  · exact Int.cast_pos
  · exact Int.cast_nonneg_iff

end Cond

variable {ι : Type*} [Fintype ι]

/-- The integer solutions of the system `S` with value `n` of the parameter coordinate `p`. -/
def solutions (S : Finset (Cond ι)) (p : ι) (n : ℤ) : Set (ι → ℤ) :=
  {x | x p = n ∧ ∀ c ∈ S, c.Sat x}

end Parametric

end

/-! ### Implementation: boxes and the elimination step -/

namespace Parametric

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! #### Boxes -/

/-- The box of integer points with `x p = n`, `|x v| ≤ R` for `v ∈ V`, and `x v = 0`
otherwise. -/
def box (V : Finset ι) (p : ι) (n R : ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun v ↦ if v = p then {n} else if v ∈ V then Icc (-R) R else {0}

theorem mem_box {V : Finset ι} {p : ι} (hp : p ∉ V) {n R : ℤ} {x : ι → ℤ} :
    x ∈ box V p n R ↔ x p = n ∧ (∀ v ∈ V, -R ≤ x v ∧ x v ≤ R) ∧
      ∀ v, v ≠ p → v ∉ V → x v = 0 := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h p, fun v hv ↦ ?_, fun v hvp hvV ↦ ?_⟩
    · have := h v
      rw [ite_eq_right (show v ≠ p by rintro rfl; exact hp hv), ite_eq_left hv] at this
      simpa using this
    · have := h v
      rw [ite_eq_right hvp, ite_eq_right hvV] at this
      simpa using this
  · rintro ⟨h₁, h₂, h₃⟩ v
    split_ifs with hvp hvV
    · subst hvp
      simpa using h₁
    · simpa using h₂ v hvV
    · simpa using h₃ v hvp hvV

theorem box_empty (p : ι) (n R : ℤ) : box ∅ p n R = {n • Pi.single p 1} := by
  have h : (fun v ↦ if v = p then ({n} : Finset ℤ) else
      if v ∈ (∅ : Finset ι) then Icc (-R) R else {0}) =
      fun v ↦ {(n • (Pi.single p 1 : ι → ℤ)) v} := by
    funext v
    by_cases hv : v = p
    · subst hv
      simp
    · simp [hv]
  rw [box, h, Fintype.piFinset_singleton]

/-- Summing over a box with one more coordinate. -/
theorem sum_box_insert {M : Type*} [AddCommMonoid M] {V : Finset ι} {p i : ι}
    (hp : p ∉ insert i V) (hi : i ∉ V) (n R : ℤ) (f : (ι → ℤ) → M) :
    ∑ x ∈ box (insert i V) p n R, f x =
      ∑ x ∈ box V p n R, ∑ t ∈ Icc (-R) R, f (update x i t) := by
  have hpV : p ∉ V := fun h ↦ hp (mem_insert_of_mem h)
  have hip : i ≠ p := fun h ↦ hp (h ▸ mem_insert_self i V)
  rw [← sum_product' (f := fun x t ↦ f (update x i t))]
  refine sum_nbij' (fun x ↦ (update x i 0, x i)) (fun y ↦ update y.1 i y.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_box hp] at hx
    obtain ⟨h₁, h₂, h₃⟩ := hx
    simp only [mem_product, mem_Icc]
    refine ⟨(mem_box hpV).mpr ⟨by rw [update_of_ne hip.symm]; exact h₁, fun v hv ↦ ?_,
      fun v hvp hvV ↦ ?_⟩, h₂ i (mem_insert_self i V)⟩
    · rw [update_of_ne (show v ≠ i from fun h ↦ hi (h ▸ hv))]
      exact h₂ v (mem_insert_of_mem hv)
    · rcases eq_or_ne v i with rfl | hvi
      · simp
      · rw [update_of_ne hvi]
        exact h₃ v hvp (by simp [hvi, hvV])
  · rintro ⟨x, t⟩ hy
    simp only [mem_product, mem_Icc] at hy
    obtain ⟨hx, ht⟩ := hy
    rw [mem_box hpV] at hx
    obtain ⟨h₁, h₂, h₃⟩ := hx
    rw [mem_box hp]
    refine ⟨by rw [update_of_ne hip.symm]; exact h₁, fun v hv ↦ ?_, fun v hvp hvV ↦ ?_⟩
    · rcases eq_or_ne v i with rfl | hvi
      · simpa using ht
      · rw [update_of_ne hvi]
        exact h₂ v ((mem_insert.mp hv).resolve_left hvi)
    · have hvi : v ≠ i := fun h ↦ hvV (h ▸ mem_insert_self i V)
      rw [update_of_ne hvi]
      exact h₃ v hvp (fun h ↦ hvV (mem_insert_of_mem h))
  · intro x _
    simp
  · rintro ⟨x, t⟩ hy
    simp only [mem_product] at hy
    have hxi : x i = 0 := ((mem_box hpV).mp hy.1).2.2 i hip hi
    simp only [update_self, update_idem, Prod.mk.injEq, and_true]
    rw [← hxi, update_eq_self]
  · intro x _
    simp

/-! #### Box conditions -/

/-- The condition `0 ≤ B x p + x v`. -/
def boxLo (B : ℕ) (p v : ι) : Cond ι := ⟨(B : ℤ) • Pi.single p 1 + Pi.single v 1, false⟩

/-- The condition `0 ≤ B x p - x v`. -/
def boxHi (B : ℕ) (p v : ι) : Cond ι := ⟨(B : ℤ) • Pi.single p 1 - Pi.single v 1, false⟩

theorem sat_boxLo {B : ℕ} {p v : ι} {x : ι → ℤ} :
    (boxLo B p v).Sat x ↔ 0 ≤ (B : ℤ) * x p + x v := by
  rw [Cond.sat_iff_int]
  simp only [boxLo, Cond.shift, add_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
    smul_eq_mul, Bool.false_eq_true, ↓reduceIte]

theorem sat_boxHi {B : ℕ} {p v : ι} {x : ι → ℤ} :
    (boxHi B p v).Sat x ↔ 0 ≤ (B : ℤ) * x p - x v := by
  rw [Cond.sat_iff_int]
  simp only [boxHi, Cond.shift, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
    smul_eq_mul, Bool.false_eq_true, ↓reduceIte]

omit [Fintype ι] in
theorem boxLo_form {B : ℕ} {p v i : ι} (hip : i ≠ p) :
    (boxLo B p v).form i = if i = v then 1 else 0 := by
  by_cases hiv : i = v
  · subst hiv
    simp [boxLo, Pi.single_eq_of_ne hip]
  · simp [boxLo, Pi.single_eq_of_ne hip, hiv]

omit [Fintype ι] in
theorem boxHi_form {B : ℕ} {p v i : ι} (hip : i ≠ p) :
    (boxHi B p v).form i = if i = v then -1 else 0 := by
  by_cases hiv : i = v
  · subst hiv
    simp [boxHi, Pi.single_eq_of_ne hip]
  · simp [boxHi, Pi.single_eq_of_ne hip, hiv]

/-! #### Conditions along a line -/

theorem dotProduct_update_of_eq_zero (a x : ι → ℤ) {i : ι} (hx : x i = 0) (t : ℤ) :
    a ⬝ᵥ update x i t = a ⬝ᵥ x + a i * t := by
  have h : update x i t = x + Pi.single i t := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hx]
    · simp [hj]
  rw [h, dotProduct_add, dotProduct_single]

theorem sat_update_of_eq_zero {c : Cond ι} {i : ι} {x : ι → ℤ} (hx : x i = 0)
    (hc : c.form i = 0) (t : ℤ) : c.Sat (update x i t) ↔ c.Sat x := by
  rw [Cond.sat_iff_int, Cond.sat_iff_int, dotProduct_update_of_eq_zero _ _ hx, hc, zero_mul,
    add_zero]

/-- The rational bound `-ℓ_c(x) / c_i` of a condition on the coordinate `i`. -/
def lam (i : ι) (c : Cond ι) (x : ι → ℤ) : ℚ := -((c.form ⬝ᵥ x : ℤ) : ℚ) / c.form i

/-- The integer lower bound `⌈(c.shift - ℓ_c(x)) / c_i⌉` of a condition with `c_i > 0`. -/
def alpha (i : ι) (c : Cond ι) (x : ι → ℤ) : ℤ :=
  ((-c.form) ⬝ᵥ x + (c.shift + c.form i - 1)) / ((c.form i).toNat : ℤ)

/-- The integer upper bound `⌊(ℓ_c(x) - c.shift) / (-c_i)⌋` of a condition with `c_i < 0`. -/
def beta (i : ι) (c : Cond ι) (x : ι → ℤ) : ℤ :=
  (c.form ⬝ᵥ x + -c.shift) / ((-c.form i).toNat : ℤ)

theorem sat_update_iff_lo {c : Cond ι} {i : ι} {x : ι → ℤ} (hx : x i = 0) (hc : 0 < c.form i)
    (t : ℤ) : c.Sat (update x i t) ↔ if c.strict then lam i c x < t else lam i c x ≤ t := by
  have ha : (0 : ℚ) < c.form i := by exact_mod_cast hc
  rw [Cond.sat_iff_int, dotProduct_update_of_eq_zero _ _ hx, lam, Cond.shift]
  split_ifs
  · rw [div_lt_iff₀ ha, show (-((c.form ⬝ᵥ x : ℤ) : ℚ) < (t : ℚ) * c.form i) ↔
      -(c.form ⬝ᵥ x) < t * c.form i by norm_cast]
    constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ ha, show (-((c.form ⬝ᵥ x : ℤ) : ℚ) ≤ (t : ℚ) * c.form i) ↔
      -(c.form ⬝ᵥ x) ≤ t * c.form i by norm_cast]
    constructor <;> intro h <;> linarith

theorem sat_update_iff_hi {c : Cond ι} {i : ι} {x : ι → ℤ} (hx : x i = 0) (hc : c.form i < 0)
    (t : ℤ) : c.Sat (update x i t) ↔ if c.strict then (t : ℚ) < lam i c x
      else (t : ℚ) ≤ lam i c x := by
  have ha : (c.form i : ℚ) < 0 := by exact_mod_cast hc
  rw [Cond.sat_iff_int, dotProduct_update_of_eq_zero _ _ hx, lam, Cond.shift]
  split_ifs
  · rw [lt_div_iff_of_neg ha, show (-((c.form ⬝ᵥ x : ℤ) : ℚ) < (t : ℚ) * c.form i) ↔
      -(c.form ⬝ᵥ x) < t * c.form i by norm_cast]
    constructor <;> intro h <;> linarith
  · rw [le_div_iff_of_neg ha, show (-((c.form ⬝ᵥ x : ℤ) : ℚ) ≤ (t : ℚ) * c.form i) ↔
      -(c.form ⬝ᵥ x) ≤ t * c.form i by norm_cast]
    constructor <;> intro h <;> linarith

theorem sat_update_iff_alpha_le {c : Cond ι} {i : ι} {x : ι → ℤ} (hx : x i = 0)
    (hc : 0 < c.form i) (t : ℤ) : c.Sat (update x i t) ↔ alpha i c x ≤ t := by
  rw [Cond.sat_iff_int, dotProduct_update_of_eq_zero _ _ hx, alpha, neg_dotProduct,
    Int.toNat_of_nonneg hc.le, Int.ediv_le_iff_le_mul hc]
  constructor <;> intro h <;> linarith

theorem sat_update_iff_le_beta {c : Cond ι} {i : ι} {x : ι → ℤ} (hx : x i = 0)
    (hc : c.form i < 0) (t : ℤ) : c.Sat (update x i t) ↔ t ≤ beta i c x := by
  have hc' : (0 : ℤ) < -c.form i := by lia
  rw [Cond.sat_iff_int, dotProduct_update_of_eq_zero _ _ hx, beta, Int.toNat_of_nonneg hc'.le,
    Int.le_ediv_iff_mul_le hc']
  constructor <;> intro h <;> linarith

/-! #### Fourier–Motzkin combinations -/

/-- The combination `c_i ℓ_{c'} - c'_i ℓ_c`, free of the coordinate `i`. -/
def fm (i : ι) (c c' : Cond ι) : ι → ℤ := c.form i • c'.form - c'.form i • c.form

omit [Fintype ι] [DecidableEq ι] in
theorem fm_apply_self (i : ι) (c c' : Cond ι) : fm i c c' i = 0 := by
  simp only [fm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem fm_eval (i : ι) {c c' : Cond ι} (x : ι → ℤ) (hc : c.form i ≠ 0) (hc' : c'.form i ≠ 0) :
    ((fm i c c' ⬝ᵥ x : ℤ) : ℚ) = ((c.form i : ℚ) * c'.form i) * (lam i c x - lam i c' x) := by
  have hc₁ : (c.form i : ℚ) ≠ 0 := by exact_mod_cast hc
  have hc₂ : (c'.form i : ℚ) ≠ 0 := by exact_mod_cast hc'
  simp only [fm, sub_dotProduct, smul_dotProduct, smul_eq_mul, lam]
  push_cast
  field_simp
  ring

omit [DecidableEq ι] in
theorem sat_iff_of_cast_eq {c : Cond ι} {x : ι → ℤ} {P q : ℚ} (hP : 0 < P)
    (h : ((c.form ⬝ᵥ x : ℤ) : ℚ) = P * q) :
    c.Sat x ↔ if c.strict then 0 < q else 0 ≤ q := by
  rw [Cond.sat_iff_int, Cond.shift]
  split_ifs
  · have e : (1 : ℤ) ≤ c.form ⬝ᵥ x ↔ (0 : ℚ) < ((c.form ⬝ᵥ x : ℤ) : ℚ) := by
      rw [Int.cast_pos]
      exact ⟨fun h ↦ by lia, fun h ↦ by lia⟩
    rw [e, h, mul_pos_iff_of_pos_left hP]
  · have e : (0 : ℤ) ≤ c.form ⬝ᵥ x ↔ (0 : ℚ) ≤ ((c.form ⬝ᵥ x : ℤ) : ℚ) :=
      Int.cast_nonneg_iff.symm
    rw [e, h, mul_nonneg_iff_of_pos_left hP]

/-- Tie-breaking key of a condition: strictness first, then a label. -/
def key2 (e : Cond ι → ℕ) (c : Cond ι) : Bool ×ₗ ℕ := toLex (c.strict, e c)

/-- Lower bounds are ordered by their rational bound, then by `key2`. -/
def keyLo (i : ι) (e : Cond ι → ℕ) (x : ι → ℤ) (c : Cond ι) : ℚ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (lam i c x, key2 e c)

/-- Upper bounds are ordered by the negative of their rational bound, then by `key2`. -/
def keyHi (i : ι) (e : Cond ι → ℕ) (x : ι → ℤ) (c : Cond ι) : ℚ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (-lam i c x, key2 e c)

/-- The lower bound `j` beats the lower bound `j'`. -/
def domLo (i : ι) (e : Cond ι → ℕ) (j j' : Cond ι) : Cond ι :=
  ⟨fm i j j', !decide (key2 e j' < key2 e j)⟩

/-- The upper bound `k` beats the upper bound `k'`. -/
def domHi (i : ι) (e : Cond ι → ℕ) (k k' : Cond ι) : Cond ι :=
  ⟨fm i k' k, !decide (key2 e k' < key2 e k)⟩

/-- The lower bound `j` and the upper bound `k` leave a nonempty rational interval. -/
def compat (i : ι) (j k : Cond ι) : Cond ι := ⟨fm i j k, j.strict || k.strict⟩

omit [DecidableEq ι] in
theorem sat_domLo {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ} {j j' : Cond ι} (hj : 0 < j.form i)
    (hj' : 0 < j'.form i) : (domLo i e j j').Sat x ↔ keyLo i e x j' < keyLo i e x j := by
  have hP : (0 : ℚ) < (j.form i : ℚ) * j'.form i := by
    have := mul_pos hj hj'
    exact_mod_cast this
  rw [sat_iff_of_cast_eq (c := domLo i e j j') hP (fm_eval i x hj.ne' hj'.ne')]
  simp only [keyLo, Prod.Lex.toLex_lt_toLex]
  by_cases h : key2 e j' < key2 e j
  · have hs : (domLo i e j j').strict = false := by simp [domLo, h]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h₁
      rcases (sub_nonneg.mp h₁).lt_or_eq with h₂ | h₂
      · exact Or.inl h₂
      · exact Or.inr ⟨h₂, h⟩
    · rintro (h₁ | ⟨h₁, -⟩) <;> linarith
  · have hs : (domLo i e j j').strict = true := by simp [domLo, h]
    simp only [hs, ↓reduceIte]
    constructor
    · intro h₁
      exact Or.inl (by linarith)
    · rintro (h₁ | ⟨-, h₁⟩)
      · linarith
      · exact absurd h₁ h

omit [DecidableEq ι] in
theorem sat_domHi {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ} {k k' : Cond ι} (hk : k.form i < 0)
    (hk' : k'.form i < 0) : (domHi i e k k').Sat x ↔ keyHi i e x k' < keyHi i e x k := by
  have hP : (0 : ℚ) < (k'.form i : ℚ) * k.form i := by
    have := mul_pos_of_neg_of_neg hk' hk
    exact_mod_cast this
  rw [sat_iff_of_cast_eq (c := domHi i e k k') hP (fm_eval i x hk'.ne hk.ne)]
  simp only [keyHi, Prod.Lex.toLex_lt_toLex]
  by_cases h : key2 e k' < key2 e k
  · have hs : (domHi i e k k').strict = false := by simp [domHi, h]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h₁
      rcases (sub_nonneg.mp h₁).lt_or_eq with h₂ | h₂
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h₁ | ⟨h₁, -⟩) <;> linarith
  · have hs : (domHi i e k k').strict = true := by simp [domHi, h]
    simp only [hs, ↓reduceIte]
    constructor
    · intro h₁
      exact Or.inl (by linarith)
    · rintro (h₁ | ⟨-, h₁⟩)
      · linarith
      · exact absurd h₁ h

omit [DecidableEq ι] in
theorem sat_compat {i : ι} {x : ι → ℤ} {j k : Cond ι} (hj : 0 < j.form i) (hk : k.form i < 0) :
    (compat i j k).Sat x ↔
      if j.strict || k.strict then lam i j x < lam i k x else lam i j x ≤ lam i k x := by
  have hP : (0 : ℚ) < -((j.form i : ℚ) * k.form i) := by
    have := mul_neg_of_pos_of_neg hj hk
    have : ((j.form i * k.form i : ℤ) : ℚ) < 0 := by exact_mod_cast this
    push_cast at this
    linarith
  rw [sat_iff_of_cast_eq (c := compat i j k) hP (q := lam i k x - lam i j x)
    (by change ((fm i j k ⬝ᵥ x : ℤ) : ℚ) = _; rw [fm_eval i x hj.ne' hk.ne]; ring)]
  change (if (j.strict || k.strict) then _ else _) ↔ _
  split_ifs
  · exact sub_pos
  · exact sub_nonneg

omit [Fintype ι] [DecidableEq ι] in
theorem strict_of_key2_le {e : Cond ι → ℕ} {c j : Cond ι} (h : key2 e c ≤ key2 e j)
    (hc : c.strict = true) : j.strict = true := by
  simp only [key2, Prod.Lex.toLex_le_toLex, hc] at h
  revert h
  cases j.strict <;> simp

theorem sat_of_keyLo_le {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ} (hx : x i = 0) {c j : Cond ι}
    (hj : 0 < j.form i) (hc : 0 < c.form i) (hle : keyLo i e x c ≤ keyLo i e x j) {t : ℤ}
    (h : j.Sat (update x i t)) : c.Sat (update x i t) := by
  rw [sat_update_iff_lo hx hj] at h
  rw [sat_update_iff_lo hx hc]
  simp only [keyLo, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨heq, hle₂⟩
  · split_ifs at h ⊢ <;> linarith
  · cases hcs : c.strict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs at h <;> linarith
    · rw [strict_of_key2_le hle₂ hcs] at h
      simp only [↓reduceIte] at h ⊢
      linarith

theorem sat_of_keyHi_le {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ} (hx : x i = 0) {c k : Cond ι}
    (hk : k.form i < 0) (hc : c.form i < 0) (hle : keyHi i e x c ≤ keyHi i e x k) {t : ℤ}
    (h : k.Sat (update x i t)) : c.Sat (update x i t) := by
  rw [sat_update_iff_hi hx hk] at h
  rw [sat_update_iff_hi hx hc]
  simp only [keyHi, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨heq, hle₂⟩
  · split_ifs at h ⊢ <;> linarith
  · simp only [neg_inj] at heq
    cases hcs : c.strict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs at h <;> linarith
    · rw [strict_of_key2_le hle₂ hcs] at h
      simp only [↓reduceIte] at h ⊢
      linarith

omit [DecidableEq ι] in
theorem alpha_le_beta_add_one {i : ι} {x : ι → ℤ} (hx : x i = 0) {j k : Cond ι}
    (hj : 0 < j.form i) (hk : k.form i < 0) (hc : (compat i j k).Sat x) :
    alpha i j x ≤ beta i k x + 1 := by
  classical
  by_contra! h
  have h₁ : ¬ j.Sat (update x i (beta i k x + 1)) := by
    rw [sat_update_iff_alpha_le hx hj]
    lia
  have h₂ : ¬ k.Sat (update x i (beta i k x + 1)) := by
    rw [sat_update_iff_le_beta hx hk]
    lia
  rw [sat_update_iff_lo hx hj] at h₁
  rw [sat_update_iff_hi hx hk] at h₂
  rw [sat_compat hj hk] at hc
  cases hjs : j.strict <;> cases hks : k.strict <;>
    simp only [hjs, hks, Bool.or_self, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, not_lt, not_le] at h₁ h₂ hc <;>
    linarith

omit [DecidableEq ι] in
theorem notMem_fiber {i : ι} {x : ι → ℤ} (hx : x i = 0) {j k : Cond ι}
    (hj : 0 < j.form i) (hk : k.form i < 0) (hc : ¬ (compat i j k).Sat x) (t : ℤ) :
    ¬ (alpha i j x ≤ t ∧ t ≤ beta i k x) := by
  classical
  rintro ⟨h₁, h₂⟩
  rw [← sat_update_iff_alpha_le hx hj, sat_update_iff_lo hx hj] at h₁
  rw [← sat_update_iff_le_beta hx hk, sat_update_iff_hi hx hk] at h₂
  rw [sat_compat hj hk] at hc
  cases hjs : j.strict <;> cases hks : k.strict <;>
    simp only [hjs, hks, Bool.or_self, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, not_lt, not_le] at h₁ h₂ hc <;>
    linarith

/-! #### The case split -/

/-- Conditions free of the coordinate `i`. -/
def zero (S : Finset (Cond ι)) (i : ι) : Finset (Cond ι) := S.filter fun c ↦ c.form i = 0

/-- Lower bounds on the coordinate `i`. -/
def lo (S : Finset (Cond ι)) (i : ι) : Finset (Cond ι) := S.filter fun c ↦ 0 < c.form i

/-- Upper bounds on the coordinate `i`. -/
def hi (S : Finset (Cond ι)) (i : ι) : Finset (Cond ι) := S.filter fun c ↦ c.form i < 0

/-- The system after eliminating `i` in the case where `j` is the active lower bound and `k`
the active upper bound. -/
def caseSet (S : Finset (Cond ι)) (i : ι) (e : Cond ι → ℕ) (j k : Cond ι) : Finset (Cond ι) :=
  insert (compat i j k) (zero S i ∪ ((lo S i).erase j).image (domLo i e j) ∪
    ((hi S i).erase k).image (domHi i e k))

theorem sat_caseSet_iff {S : Finset (Cond ι)} {i : ι} {e : Cond ι → ℕ} {j k : Cond ι}
    {x : ι → ℤ} : (∀ c ∈ caseSet S i e j k, c.Sat x) ↔
      (compat i j k).Sat x ∧ (∀ c ∈ zero S i, c.Sat x) ∧
        (∀ j' ∈ lo S i, j' ≠ j → (domLo i e j j').Sat x) ∧
        (∀ k' ∈ hi S i, k' ≠ k → (domHi i e k k').Sat x) := by
  simp only [caseSet, forall_mem_insert, forall_mem_union, forall_mem_image, mem_erase]
  constructor
  · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, fun j' hj' hne ↦ h₃ ⟨hne, hj'⟩, fun k' hk' hne ↦ h₄ ⟨hne, hk'⟩⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, ⟨h₂, fun j' hj' ↦ h₃ j' hj'.2 hj'.1⟩, fun k' hk' ↦ h₄ k' hk'.2 hk'.1⟩

theorem zero_subset_caseSet (S : Finset (Cond ι)) (i : ι) (e : Cond ι → ℕ) (j k : Cond ι) :
    zero S i ⊆ caseSet S i e j k := fun _ hc ↦
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ hc))

omit [DecidableEq ι] in
theorem forall_domLo_iff {S : Finset (Cond ι)} {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ}
    {j₀ j : Cond ι} (hj₀ : j₀ ∈ lo S i) (hmax : ∀ c ∈ lo S i, keyLo i e x c ≤ keyLo i e x j₀)
    (hinj : ∀ c ∈ lo S i, ∀ c' ∈ lo S i, key2 e c = key2 e c' → c = c') (hj : j ∈ lo S i) :
    (∀ j' ∈ lo S i, j' ≠ j → (domLo i e j j').Sat x) ↔ j = j₀ := by
  have hpos : ∀ c ∈ lo S i, 0 < c.form i := fun c hc ↦ (mem_filter.mp hc).2
  constructor
  · intro h
    by_contra hne
    have := (sat_domLo (hpos j hj) (hpos j₀ hj₀)).mp (h j₀ hj₀ (Ne.symm hne))
    exact absurd (hmax j hj) (not_le.mpr this)
  · rintro rfl j' hj' hne
    rw [sat_domLo (hpos j hj) (hpos j' hj')]
    refine lt_of_le_of_ne (hmax j' hj') fun heq ↦ hne (hinj j' hj' j hj ?_)
    simpa [keyLo] using congrArg (fun z ↦ (ofLex z).2) heq

omit [DecidableEq ι] in
theorem forall_domHi_iff {S : Finset (Cond ι)} {i : ι} {e : Cond ι → ℕ} {x : ι → ℤ}
    {k₀ k : Cond ι} (hk₀ : k₀ ∈ hi S i) (hmax : ∀ c ∈ hi S i, keyHi i e x c ≤ keyHi i e x k₀)
    (hinj : ∀ c ∈ hi S i, ∀ c' ∈ hi S i, key2 e c = key2 e c' → c = c') (hk : k ∈ hi S i) :
    (∀ k' ∈ hi S i, k' ≠ k → (domHi i e k k').Sat x) ↔ k = k₀ := by
  have hneg : ∀ c ∈ hi S i, c.form i < 0 := fun c hc ↦ (mem_filter.mp hc).2
  constructor
  · intro h
    by_contra hne
    have := (sat_domHi (hneg k hk) (hneg k₀ hk₀)).mp (h k₀ hk₀ (Ne.symm hne))
    exact absurd (hmax k hk) (not_le.mpr this)
  · rintro rfl k' hk' hne
    rw [sat_domHi (hneg k hk) (hneg k' hk')]
    refine lt_of_le_of_ne (hmax k' hk') fun heq ↦ hne (hinj k' hk' k hk ?_)
    simpa [keyHi] using congrArg (fun z ↦ (ofLex z).2) heq

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **Elimination of one variable, pointwise.** For a point `x` with `x i = 0`, the sum over
the line `t ↦ update x i t` of the weight on solutions equals the sum over the cases `(j, k)`
of the case weights `G j k` on the case systems. -/
theorem sum_fiber_eq {S : Finset (Cond ι)} {i : ι} {e : Cond ι → ℕ} (he : Set.InjOn e S)
    {x : ι → ℤ} (hx : x i = 0) (hlo : (lo S i).Nonempty) (hhi : (hi S i).Nonempty) {R : ℤ}
    (hR : ∀ t, (∀ c ∈ S, c.Sat (update x i t)) → -R ≤ t ∧ t ≤ R) (w : (ι → ℤ) → K)
    (G : Cond ι → Cond ι → (ι → ℤ) → K)
    (hG : ∀ j ∈ lo S i, ∀ k ∈ hi S i, alpha i j x ≤ beta i k x + 1 →
      ∑ t ∈ Icc (alpha i j x) (beta i k x), w (update x i t) = G j k x) :
    ∑ t ∈ Icc (-R) R, (if ∀ c ∈ S, c.Sat (update x i t) then w (update x i t) else 0) =
      ∑ j ∈ lo S i, ∑ k ∈ hi S i,
        if ∀ c ∈ caseSet S i e j k, c.Sat x then G j k x else 0 := by
  have hinj : ∀ c ∈ S, ∀ c' ∈ S, key2 e c = key2 e c' → c = c' := fun c hc c' hc' h ↦
    he hc hc' (by simpa [key2] using congrArg (fun z ↦ (ofLex z).2) h)
  have hloS : ∀ c ∈ lo S i, c ∈ S := fun c hc ↦ (mem_filter.mp hc).1
  have hhiS : ∀ c ∈ hi S i, c ∈ S := fun c hc ↦ (mem_filter.mp hc).1
  by_cases h₀ : ∀ c ∈ zero S i, c.Sat x
  swap
  · obtain ⟨c, hc, hcx⟩ := not_forall₂.mp h₀
    have hc₀ : c.form i = 0 := (mem_filter.mp hc).2
    have hl : ∀ t, ¬ ∀ c ∈ S, c.Sat (update x i t) := fun t h ↦
      hcx ((sat_update_of_eq_zero hx hc₀ t).mp (h c (mem_filter.mp hc).1))
    have hr : ∀ j k, ¬ ∀ c ∈ caseSet S i e j k, c.Sat x := fun j k h ↦
      hcx (h c (zero_subset_caseSet S i e j k hc))
    simp [hl, hr]
  obtain ⟨j₀, hj₀, hmax⟩ := (lo S i).exists_max_image (keyLo i e x) hlo
  obtain ⟨k₀, hk₀, hmaxk⟩ := (hi S i).exists_max_image (keyHi i e x) hhi
  have hj₀' : 0 < j₀.form i := (mem_filter.mp hj₀).2
  have hk₀' : k₀.form i < 0 := (mem_filter.mp hk₀).2
  -- the right-hand side
  have hcase : ∀ j ∈ lo S i, ∀ k ∈ hi S i, (∀ c ∈ caseSet S i e j k, c.Sat x) ↔
      j = j₀ ∧ k = k₀ ∧ (compat i j k).Sat x := by
    intro j hj k hk
    rw [sat_caseSet_iff, forall_domLo_iff hj₀ hmax (fun c hc c' hc' ↦ hinj c (hloS c hc) c'
      (hloS c' hc')) hj, forall_domHi_iff hk₀ hmaxk (fun c hc c' hc' ↦ hinj c (hhiS c hc) c'
      (hhiS c' hc')) hk]
    tauto
  have hrhs : (∑ j ∈ lo S i, ∑ k ∈ hi S i,
      if ∀ c ∈ caseSet S i e j k, c.Sat x then G j k x else 0) =
      if (compat i j₀ k₀).Sat x then G j₀ k₀ x else 0 := by
    rw [sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ if_congr (hcase j hj k hk) rfl rfl]
    rw [sum_eq_single j₀ (fun j _ hj ↦ sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hj h.1)
      (fun h ↦ absurd hj₀ h), sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right fun h ↦ hk h.2.1)
      (fun h ↦ absurd hk₀ h)]
    simp
  -- the fiber is an interval
  have hfib : ∀ t, (∀ c ∈ S, c.Sat (update x i t)) ↔ alpha i j₀ x ≤ t ∧ t ≤ beta i k₀ x := by
    intro t
    constructor
    · intro h
      exact ⟨(sat_update_iff_alpha_le hx hj₀' t).mp (h j₀ (hloS j₀ hj₀)),
        (sat_update_iff_le_beta hx hk₀' t).mp (h k₀ (hhiS k₀ hk₀))⟩
    · rintro ⟨h₁, h₂⟩ c hc
      rcases lt_trichotomy (c.form i) 0 with hneg | hzero | hpos
      · exact sat_of_keyHi_le hx hk₀' hneg (hmaxk c (mem_filter.mpr ⟨hc, hneg⟩))
          ((sat_update_iff_le_beta hx hk₀' t).mpr h₂)
      · exact (sat_update_of_eq_zero hx hzero t).mpr (h₀ c (mem_filter.mpr ⟨hc, hzero⟩))
      · exact sat_of_keyLo_le hx hj₀' hpos (hmax c (mem_filter.mpr ⟨hc, hpos⟩))
          ((sat_update_iff_alpha_le hx hj₀' t).mpr h₁)
  rw [sum_congr rfl fun t _ ↦ if_congr (hfib t) rfl rfl, ← sum_filter]
  have hfilt : (Icc (-R) R).filter (fun t ↦ alpha i j₀ x ≤ t ∧ t ≤ beta i k₀ x) =
      Icc (alpha i j₀ x) (beta i k₀ x) := by
    ext t
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR t ((hfib t).mpr h), h⟩⟩
  rw [hfilt, hrhs]
  split_ifs with hc
  · exact hG j₀ hj₀ k₀ hk₀ (alpha_le_beta_add_one hx hj₀' hk₀' hc)
  · rw [Icc_eq_empty fun h ↦ notMem_fiber hx hj₀' hk₀' hc _ ⟨le_rfl, h⟩, sum_empty]

omit [CharZero K] in
/-- A finite sum of univariate quasi-polynomials (of various periods) is a quasi-polynomial. -/
theorem isQuasiPolynomial₁_sum {α : Type*} (s : Finset α) {M : α → ℕ} {f : α → ℤ → K}
    (hf : ∀ a ∈ s, IsQuasiPolynomial₁ (M a) (f a)) :
    IsQuasiPolynomial₁ (∏ a ∈ s, M a) fun n ↦ ∑ a ∈ s, f a n := by
  have hpos : 0 < ∏ a ∈ s, M a := prod_pos fun a ha ↦ IsQuasiPolynomial.pos (hf a ha)
  exact IsQuasiPolynomial.sum (f := fun a (x : Unit → ℤ) ↦ f a (x ())) s hpos fun a ha ↦
    IsQuasiPolynomial.of_dvd (hf a ha) (dvd_prod_of_mem M ha) hpos

/-- **Main induction.** Summing a quasi-polynomial weight over the solutions in a box, when
the system contains the box conditions, gives a quasi-polynomial for `n ≥ 1`. -/
theorem sum_box_isQuasiPolynomial (B : ℕ) (p : ι) (V : Finset ι) (hp : p ∉ V)
    (S : Finset (Cond ι)) (hS : ∀ v ∈ V, boxLo B p v ∈ S ∧ boxHi B p v ∈ S) {N : ℕ}
    {w : (ι → ℤ) → K} (hw : IsQuasiPolynomial N w) :
    ∃ M g, IsQuasiPolynomial₁ M g ∧ ∀ n : ℤ, 0 < n →
      ∑ x ∈ box V p n (B * n), (if ∀ c ∈ S, c.Sat x then w x else 0) = g n := by
  induction V using Finset.induction_on generalizing S N w with
  | empty =>
    by_cases hS₁ : ∀ c ∈ S, c.Sat (Pi.single p (1 : ℤ))
    · refine ⟨N, fun n ↦ w (n • Pi.single p 1 + 0), hw.isQuasiPolynomial₁_comp_smul_add _ 0,
        fun n hn ↦ ?_⟩
      beta_reduce
      rw [box_empty, sum_singleton, add_zero, ite_eq_left]
      exact fun c hc ↦ (c.sat_smul hn _).mpr (hS₁ c hc)
    · refine ⟨N, fun _ ↦ 0, IsQuasiPolynomial.const 0 hw.pos, fun n hn ↦ ?_⟩
      rw [box_empty, sum_singleton, ite_eq_right]
      exact fun h ↦ hS₁ fun c hc ↦ (c.sat_smul hn _).mp (h c hc)
  | insert i V hiV ih =>
    have hpV : p ∉ V := fun h ↦ hp (mem_insert_of_mem h)
    have hip : i ≠ p := fun h ↦ hp (h ▸ mem_insert_self i V)
    -- labels for tie-breaking
    let e : Cond ι → ℕ := fun c ↦ S.toList.idxOf c
    have he : Set.InjOn e S := fun c hc c' _ h ↦
      (List.idxOf_inj (mem_toList.mpr hc)).mp h
    -- the box conditions of `i` are a lower and an upper bound
    have hlo : boxLo B p i ∈ lo S i :=
      mem_filter.mpr ⟨(hS i (mem_insert_self i V)).1, by simp [boxLo_form hip]⟩
    have hhi : boxHi B p i ∈ hi S i :=
      mem_filter.mpr ⟨(hS i (mem_insert_self i V)).2, by simp [boxHi_form hip]⟩
    -- the case weights
    have hGex : ∀ j ∈ lo S i, ∀ k ∈ hi S i, ∃ M, ∃ F : (ι → ℤ) → K,
        IsQuasiPolynomial M F ∧ ∀ y, alpha i j y ≤ beta i k y + 1 →
          ∑ t ∈ Icc (alpha i j y) (beta i k y), w (update y i t) = F y := by
      intro j hj k hk
      have hj' : 0 < j.form i := (mem_filter.mp hj).2
      have hk' : k.form i < 0 := (mem_filter.mp hk).2
      obtain ⟨F, hF, hFe⟩ := hw.exists_sum_Icc_ediv i (-j.form) (j.shift + j.form i - 1)
        (c := (j.form i).toNat) (by lia) k.form (-k.shift) (c' := (-k.form i).toNat) (by lia)
      exact ⟨_, F, hF, hFe⟩
    choose! MG G hMG hG using hGex
    -- the case sums, by induction
    have hIH : ∀ j ∈ lo S i, ∀ k ∈ hi S i, ∃ M g, IsQuasiPolynomial₁ M g ∧ ∀ n : ℤ, 0 < n →
        ∑ x ∈ box V p n (B * n),
          (if ∀ c ∈ caseSet S i e j k, c.Sat x then G j k x else 0) = g n := by
      intro j hj k hk
      refine ih hpV (caseSet S i e j k) (fun v hv ↦ ?_) (N := MG j k) (w := G j k)
        (hMG j hj k hk)
      have hvi : i ≠ v := fun h ↦ hiV (h ▸ hv)
      obtain ⟨h₁, h₂⟩ := hS v (mem_insert_of_mem hv)
      exact ⟨zero_subset_caseSet S i e j k (mem_filter.mpr ⟨h₁, by simp [boxLo_form hip, hvi]⟩),
        zero_subset_caseSet S i e j k (mem_filter.mpr ⟨h₂, by simp [boxHi_form hip, hvi]⟩)⟩
    choose! M g hM hg using hIH
    refine ⟨∏ j ∈ lo S i, ∏ k ∈ hi S i, M j k, fun n ↦ ∑ j ∈ lo S i, ∑ k ∈ hi S i, g j k n,
      isQuasiPolynomial₁_sum _ fun j hj ↦ isQuasiPolynomial₁_sum _ fun k hk ↦ hM j hj k hk,
      fun n hn ↦ ?_⟩
    rw [sum_box_insert hp hiV]
    have hfib : ∀ x ∈ box V p n (B * n),
        ∑ t ∈ Icc (-(B * n)) (B * n),
          (if ∀ c ∈ S, c.Sat (update x i t) then w (update x i t) else 0) =
        ∑ j ∈ lo S i, ∑ k ∈ hi S i,
          if ∀ c ∈ caseSet S i e j k, c.Sat x then G j k x else 0 := by
      intro x hx
      obtain ⟨hxp, -, hx₀⟩ := (mem_box hpV).mp hx
      have hxi : x i = 0 := hx₀ i hip hiV
      refine sum_fiber_eq he hxi ⟨_, hlo⟩ ⟨_, hhi⟩ (fun t ht ↦ ?_) w G
        (fun j hj k hk ↦ hG j hj k hk x)
      have h₁ := sat_boxLo.mp (ht _ (hS i (mem_insert_self i V)).1)
      have h₂ := sat_boxHi.mp (ht _ (hS i (mem_insert_self i V)).2)
      simp only [update_self, update_of_ne hip.symm, hxp] at h₁ h₂
      constructor <;> linarith
    beta_reduce
    rw [sum_congr rfl hfib, sum_comm (s := box V p n (B * n)) (t := lo S i)]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_comm (s := box V p n (B * n)) (t := hi S i)]
    exact sum_congr rfl fun k hk ↦ hg j hj k hk n hn

/-- With a bound `|x i| ≤ B n` on the solutions, the solutions with parameter `n ≥ 1` are the
points of the box `[-B n, B n]` satisfying the system extended by the box conditions. -/
theorem solutions_eq_filter_box {S : Finset (Cond ι)} {p : ι} {B : ℕ}
    (hB : ∀ n : ℤ, 0 < n → ∀ x ∈ solutions S p n, ∀ i, |x i| ≤ B * n) {n : ℤ} (hn : 0 < n) :
    solutions S p n = ↑((box ((univ : Finset ι).erase p) p n (B * n)).filter fun x ↦
      ∀ c ∈ S ∪ (((univ : Finset ι).erase p).image (boxLo B p) ∪
        ((univ : Finset ι).erase p).image (boxHi B p)), c.Sat x) := by
  have hp : p ∉ univ.erase p := notMem_erase p univ
  ext x
  simp only [coe_filter, Set.mem_ofPred_eq]
  rw [mem_box hp]
  constructor
  · rintro ⟨hxp, hxS⟩
    have hb := hB n hn x ⟨hxp, hxS⟩
    refine ⟨⟨hxp, fun v _ ↦ abs_le.mp (hb v), fun v hvp hv ↦ absurd (mem_erase.mpr
      ⟨hvp, mem_univ v⟩) hv⟩, fun c hc ↦ ?_⟩
    rcases mem_union.mp hc with hc | hc
    · exact hxS c hc
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨v, -, rfl⟩ := mem_image.mp hc
      rw [sat_boxLo, hxp]
      linarith [(abs_le.mp (hb v)).1]
    · obtain ⟨v, -, rfl⟩ := mem_image.mp hc
      rw [sat_boxHi, hxp]
      linarith [(abs_le.mp (hb v)).2]
  · rintro ⟨⟨hxp, -, -⟩, hxS⟩
    exact ⟨hxp, fun c hc ↦ hxS c (mem_union_left _ hc)⟩

end Parametric

/-! ### Main results -/

public section

namespace Parametric

open Finset

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [CharZero K]

/-- A bound on the rational solutions with parameter `1` gives a bound `|x i| ≤ B n` on the
integer solutions with parameter `n ≥ 1`. -/
theorem exists_bound_of_rat {S : Finset (Cond ι)} {p : ι}
    (hS : ∃ B : ℚ, ∀ x : ι → ℚ, x p = 1 → (∀ c ∈ S, c.Sat x) → ∀ i, |x i| ≤ B) :
    ∃ B : ℕ, ∀ n : ℤ, 0 < n → ∀ x ∈ solutions S p n, ∀ i, |x i| ≤ B * n := by
  obtain ⟨B, hB⟩ := hS
  refine ⟨⌈B⌉₊, fun n hn x hx i ↦ ?_⟩
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have h₁ := hB ((n : ℚ)⁻¹ • fun j ↦ (x j : ℚ)) (by simp [hx.1, hnq.ne'])
    (fun c hc ↦ (c.sat_smul (inv_pos.mpr hnq) _).mpr ((c.sat_intCast x).mpr (hx.2 c hc))) i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hnq, inv_mul_le_iff₀ hnq,
    mul_comm] at h₁
  have h₂ : |(x i : ℚ)| ≤ (⌈B⌉₊ : ℚ) * n :=
    h₁.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil B) hnq.le)
  exact_mod_cast h₂

/-- The solutions of a bounded system are finite for every parameter value `n ≥ 1`. -/
theorem finite_solutions {S : Finset (Cond ι)} {p : ι}
    (hS : ∃ B : ℚ, ∀ x : ι → ℚ, x p = 1 → (∀ c ∈ S, c.Sat x) → ∀ i, |x i| ≤ B) {n : ℤ}
    (hn : 0 < n) : (solutions S p n).Finite := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_of_rat hS
  rw [solutions_eq_filter_box hB hn]
  exact finite_toSet _

/-- **Parametric lattice-point sums are quasi-polynomials.** Let `S` be a finite system of
homogeneous integer conditions (weak or strict) on `ℤ^ι` whose rational solutions with
`x p = 1` are bounded, and let `w` be a quasi-polynomial. Then there is a univariate
quasi-polynomial `g` with `∑ x ∈ solutions S p n, w x = g n` for every `n ≥ 1`. -/
theorem sum_isQuasiPolynomial (S : Finset (Cond ι)) (p : ι)
    (hS : ∃ B : ℚ, ∀ x : ι → ℚ, x p = 1 → (∀ c ∈ S, c.Sat x) → ∀ i, |x i| ≤ B) {N : ℕ}
    {w : (ι → ℤ) → K} (hw : IsQuasiPolynomial N w) :
    ∃ M g, IsQuasiPolynomial₁ M g ∧ ∀ n : ℤ, 0 < n → ∑ᶠ x ∈ solutions S p n, w x = g n := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_of_rat hS
  have hp : p ∉ univ.erase p := notMem_erase p univ
  obtain ⟨M, g, hg, hgn⟩ := sum_box_isQuasiPolynomial B p (univ.erase p) hp
    (S ∪ ((univ.erase p).image (boxLo B p) ∪ (univ.erase p).image (boxHi B p)))
    (fun v hv ↦ ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hv)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hv))⟩) hw
  refine ⟨M, g, hg, fun n hn ↦ ?_⟩
  rw [solutions_eq_filter_box hB hn, finsum_mem_coe_finset, sum_filter]
  exact hgn n hn

/-- **The number of solutions is a quasi-polynomial** for `n ≥ 1` (the weight `1`). -/
theorem ncard_isQuasiPolynomial (S : Finset (Cond ι)) (p : ι)
    (hS : ∃ B : ℚ, ∀ x : ι → ℚ, x p = 1 → (∀ c ∈ S, c.Sat x) → ∀ i, |x i| ≤ B) :
    ∃ M, ∃ g : ℤ → K, IsQuasiPolynomial₁ M g ∧ ∀ n : ℤ, 0 < n →
      ((solutions S p n).ncard : K) = g n := by
  classical
  obtain ⟨M, g, hg, hgn⟩ := sum_isQuasiPolynomial (K := K) S p hS
    (IsQuasiPolynomial.const (σ := ι) (1 : K) one_pos)
  obtain ⟨B, hB⟩ := exists_bound_of_rat hS
  refine ⟨M, g, hg, fun n hn ↦ ?_⟩
  rw [← hgn n hn, solutions_eq_filter_box hB hn, Set.ncard_coe_finset, finsum_mem_coe_finset,
    sum_const, nsmul_eq_mul, mul_one]

end Parametric

end
