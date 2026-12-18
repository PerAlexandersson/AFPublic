/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.ShearBallot
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-! # Leading exponents for two matrices -/

public section

namespace LittlewoodRichardson.MatrixPair

open MvPolynomial Finset

/-- All columns of the first matrix precede the columns of the second. -/
abbrev Col (r : ℕ) := Fin r ⊕ₗ Fin r

/-- The order on the two square matrices reads each column from the top. -/
abbrev Var (r : ℕ) := Col r ×ₗ Fin r

variable {r : ℕ} {K : Type} [Field K]

abbrev left (j : Fin r) : Col r := toLex (Sum.inl j)
abbrev right (j : Fin r) : Col r := toLex (Sum.inr j)
abbrev entry (j : Col r) (i : Fin r) : Var r := toLex (j, i)

/-- The three triangular symmetries of a tensor product polynomial. -/
structure Triangular (P : MvPolynomial (Var r) K) : Prop where
  rows : ∀ i j : Fin r, i < j →
    P.ShearInvariant (fun z => entry z i) (fun z => entry z j)
  first : ∀ i j : Fin r, i < j → P.ShearInvariant (entry (left i)) (entry (left j))
  second : ∀ i j : Fin r, i < j → P.ShearInvariant (entry (right i)) (entry (right j))

/-- The exponent constraints from consecutive prefix comparisons. -/
structure Ballot (a : Var r →₀ ℕ) : Prop where
  rows : ∀ i j : Fin r, i < j → ∀ k : Col r,
    a (entry k j) + ∑ z : Col r with z < k, a (entry z j) ≤
      ∑ z : Col r with z < k, a (entry z i)
  first : ∀ i j : Fin r, i < j → ∀ k : Fin r,
    a (entry (left j) k) + ∑ z : Fin r with z < k, a (entry (left j) z) ≤
      ∑ z : Fin r with z < k, a (entry (left i) z)
  second : ∀ i j : Fin r, i < j → ∀ k : Fin r,
    a (entry (right j) k) + ∑ z : Fin r with z < k, a (entry (right j) z) ≤
      ∑ z : Fin r with z < k, a (entry (right i) z)

theorem Triangular.ballot [Infinite K] [CharZero K] {P : MvPolynomial (Var r) K}
    (h : Triangular P) (hne : P ≠ 0) : Ballot (MonomialOrder.lex.degree P) := by
  have sm (i : Col r) : StrictMono (entry i) :=
    fun _ _ hlt => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hlt⟩)
  have hc (i j : Col r) (hij : i < j) (hs : P.ShearInvariant (entry i) (entry j)) :=
    hs.ballot hne (sm i) (sm j).injective
      (fun _ _ he => hij.ne (congrArg Prod.fst (toLex.injective he)))
      (fun _ => Prod.Lex.toLex_lt_toLex.mpr (.inl hij))
  refine ⟨?_, fun i j hij => hc _ _ (Sum.Lex.inl_lt_inl_iff.mpr hij) (h.first i j hij),
    fun i j hij => hc _ _ (Sum.Lex.inr_lt_inr_iff.mpr hij) (h.second i j hij)⟩
  intro i j hij
  exact (h.rows i j hij).ballot hne
    (fun _ _ hlt => Prod.Lex.toLex_lt_toLex.mpr (.inl hlt))
    (fun _ _ he => congrArg Prod.fst (toLex.injective he))
    (fun _ _ he => hij.ne (congrArg Prod.snd (toLex.injective he)))
    (fun _ => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hij⟩))

theorem sum_col (f : Col r → ℕ) :
    ∑ c, f c = (∑ i, f (left i)) + ∑ i, f (right i) := by
  rw [← Equiv.sum_comp toLex f, Fintype.sum_sum_type]

theorem sum_before_left (f : Col r → ℕ) (k : Fin r) :
    ∑ c : Col r with c < left k, f c = ∑ i : Fin r with i < k, f (left i) := by
  rw [sum_filter, sum_col]
  simp [left, right, sum_filter]

theorem sum_before_right (f : Col r → ℕ) (k : Fin r) :
    ∑ c : Col r with c < right k, f c =
      (∑ i, f (left i)) + ∑ i : Fin r with i < k, f (right i) := by
  rw [sum_filter, sum_col]
  simp [left, right, sum_filter]

private theorem triangular_zero (f : Fin r → Fin r → ℕ)
    (h : ∀ i j : Fin r, i < j → ∀ k : Fin r,
      f j k + ∑ z : Fin r with z < k, f j z ≤ ∑ z : Fin r with z < k, f i z)
    (i j : Fin r) (hij : i < j) : f j i = 0 := by
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    have H := h i j hij i
    have hz : ∑ z : Fin r with z < i, f i z = 0 := by
      exact sum_eq_zero fun z hz => ih z (mem_filter.mp hz).2 i (mem_filter.mp hz).2
    lia

variable {a : Var r →₀ ℕ}

/-- The first matrix contributes only diagonal entries. -/
theorem Ballot.diagonal (h : Ballot a) {i j : Fin r} (hij : i ≠ j) :
    a (entry (left i) j) = 0 := by
  rcases hij.lt_or_gt with hlt | hgt
  · refine triangular_zero (fun y x => a (entry (left x) y)) ?_ i j hlt
    intro t u htu k
    have H := h.rows t u htu (left k)
    rw [sum_before_left, sum_before_left] at H
    exact H
  exact triangular_zero (fun x y => a (entry (left x) y)) h.first j i hgt

theorem Ballot.row_sum (h : Ballot a) (j : Fin r) :
    ∑ i, a (entry (left i) j) = a (entry (left j) j) :=
  sum_eq_single_of_mem j (mem_univ _) fun _ _ hne => h.diagonal hne

theorem Ballot.col_sum (h : Ballot a) (j : Fin r) :
    ∑ i, a (entry (left j) i) = a (entry (left j) j) :=
  sum_eq_single_of_mem j (mem_univ _) fun _ _ hne => h.diagonal hne.symm

/-- The row inequalities in the second matrix have a diagonal offset. -/
theorem Ballot.interlace (h : Ballot a) {i j : Fin r} (hij : i < j) (k : Fin r) :
    a (entry (left j) j) + (∑ z : Fin r with z < k, a (entry (right z) j)) +
      a (entry (right k) j) ≤
    a (entry (left i) i) + ∑ z : Fin r with z < k, a (entry (right z) i) := by
  have H := h.rows i j hij (right k)
  rw [sum_before_right, sum_before_right, h.row_sum, h.row_sum, add_comm] at H
  exact H

end LittlewoodRichardson.MatrixPair
