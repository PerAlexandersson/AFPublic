/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Complete homogeneous polynomials in a range of variables

`LatticePath.hRange w r a b` is the complete homogeneous symmetric polynomial of degree `r` in
the "variables" `w a, w (a + 1), …, w b`: the sum over multisets of size `r` drawn from
`{a, …, b}` of the product of `w`.  For `b < a` the range is empty, so `hRange w 0 a b = 1` and
`hRange w r a b = 0` for `r > 0`.

The proofs were found by Aristotle (Harmonic) and ported to Lean 4.35.
-/

@[expose] public section

open Finset

namespace LatticePath

variable {R : Type*} [CommSemiring R]

/-- The complete homogeneous polynomial of degree `r` in `w a, …, w b`. -/
def hRange (w : ℕ → R) (r a b : ℕ) : R :=
  ∑ s ∈ (Icc a b).sym r, ((s : Multiset ℕ).map w).prod

theorem hRange_zero (w : ℕ → R) (a b : ℕ) : hRange w 0 a b = 1 := by
  simp [hRange]
  rfl

theorem hRange_of_lt (w : ℕ → R) {r a b : ℕ} (hr : 0 < r) (hab : b < a) :
    hRange w r a b = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hr
  have : Icc a b = ∅ := Finset.Icc_eq_empty (by lia)
  simp [hRange, this]

theorem hRange_self (w : ℕ → R) (r a : ℕ) : hRange w r a a = w a ^ r := by
  simp [hRange, Finset.sym_singleton, Sym.coe_replicate, Multiset.map_replicate]

/-- Splitting off the top variable `w (c + 1)`. -/
theorem hRange_succ_top (w : ℕ → R) (r a c : ℕ) (hac : a ≤ c + 1) :
    hRange w r a (c + 1) = ∑ j ∈ range (r + 1), hRange w (r - j) a c * w (c + 1) ^ j := by
  have hins : Icc a (c+1) = insert (c+1) (Icc a c) := by ext x; simp; lia
  have hnot : c+1 ∉ Icc a c := by simp
  unfold hRange
  rw [hins, ← Finset.sum_coe_sort, ← (symInsertEquiv hnot).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [symInsertEquiv_symm_apply_coe, Sym.coe_fill, Multiset.map_add, Multiset.prod_add,
    Sym.coe_replicate, Multiset.map_replicate, Multiset.prod_replicate]
  rw [Finset.sum_range (fun j => (∑ s ∈ (Icc a c).sym (r - j),
      ((s : Multiset ℕ).map w).prod) * w (c + 1) ^ j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_coe_sort _
    (fun s : Sym ℕ (r - i) => ((s : Multiset ℕ).map w).prod * w (c + 1) ^ (i : ℕ))

/-- Generating-function form of `hRange_succ_top`. -/
theorem hRange_powerSeries_succ (w : ℕ → R) (a c : ℕ) (hac : a ≤ c + 1) :
    PowerSeries.mk (fun r => hRange w r a (c + 1)) =
      PowerSeries.mk (fun r => hRange w r a c) *
        PowerSeries.mk (fun r => hRange w r (c + 1) (c + 1)) := by
  ext r
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, hRange_succ_top w r a c hac,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk (fun r => hRange w r a c)) *
        PowerSeries.coeff j (PowerSeries.mk (fun r => hRange w r (c + 1) (c + 1))))]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [PowerSeries.coeff_mk, hRange_self]
  congr 2; lia

/-- Splitting off the top two variables `w (c + 1)`, `w (c + 2)`. -/
theorem hRange_succ_succ_top (w : ℕ → R) (r a c : ℕ) (hac : a ≤ c + 1) :
    hRange w r a (c + 2) =
      ∑ j ∈ range (r + 1), hRange w (r - j) a c * hRange w j (c + 1) (c + 2) := by
  have h1 := hRange_powerSeries_succ w a (c+1) (by lia)
  have h2 := hRange_powerSeries_succ w a c hac
  have h3 := hRange_powerSeries_succ w (c+1) (c+1) (by lia)
  rw [h2, mul_assoc, ← h3] at h1
  have := congrArg (PowerSeries.coeff r) h1
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk (fun r => hRange w r a c)) *
        PowerSeries.coeff j (PowerSeries.mk (fun r => hRange w r (c + 1) (c + 1 + 1))))] at this
  rw [this, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [PowerSeries.coeff_mk]
  congr 2; lia

end LatticePath
