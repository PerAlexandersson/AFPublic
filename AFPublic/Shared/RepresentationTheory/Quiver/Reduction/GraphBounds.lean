/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # The numerical local-quiver bound -/

@[expose] public section

namespace Quiver.RepSpace.Reduction

open Finset

variable {I : Type*} [Fintype I]

/-- Cycle dimension of a connected local quiver. -/
def cycleDimension (h : I → I → ℤ) : ℤ :=
  1 - Fintype.card I + ∑ i, ∑ j, h i j

/-- Local Euler form at a multiplicity vector. -/
def localEuler (h : I → I → ℤ) (m : I → ℤ) : ℤ :=
  ∑ i, m i ^ 2 - ∑ i, ∑ j, h i j * (m i * m j)

/-- Total incident degree, with each loop counted twice. -/
def incidentDegree (h : I → I → ℤ) (i : I) : ℤ :=
  (∑ j, h i j) + ∑ j, h j i

/-- The graph calculation of companion `reduction-theorem-2`.
The bounds are integral, so no rounding convention is hidden. -/
theorem localEuler_lower_bound (h : I → I → ℤ) (m : I → ℤ) (M : ℤ)
    (hh : ∀ i j, 0 ≤ h i j) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ M)
    (hd : ∀ i, 2 ≤ incidentDegree h i) :
    -M ^ 2 * (cycleDimension h - 1) ≤ localEuler h m := by
  have hedge : 2 * (∑ i, ∑ j, h i j * (m i * m j)) ≤
      ∑ i, incidentDegree h i * m i ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ j, h i j * (m i ^ 2 + m j ^ 2) := by
        simp only [mul_sum]
        exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
          nlinarith [mul_nonneg (hh i j) (sq_nonneg (m i - m j))]
      _ = _ := by
        simp only [mul_add, sum_add_distrib, incidentDegree, add_mul, sum_mul]
        congr 1
        rw [sum_comm]
  have hvertex : ∑ i, (2 - incidentDegree h i) * M ^ 2 ≤
      ∑ i, (2 - incidentDegree h i) * m i ^ 2 := by
    refine sum_le_sum fun i _ ↦ ?_
    have hs : m i ^ 2 ≤ M ^ 2 := by nlinarith [(hm i).1, (hm i).2]
    exact mul_le_mul_of_nonpos_left hs (by linarith [hd i])
  have htotal : ∑ i, incidentDegree h i = 2 * (∑ i, ∑ j, h i j) := by
    simp only [incidentDegree, sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ h j i)]
    ring
  have hid : ∑ i, (2 - incidentDegree h i) * M ^ 2 =
      -2 * M ^ 2 * (cycleDimension h - 1) := by
    rw [← sum_mul]
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, htotal,
      cycleDimension]
    ring
  rw [hid] at hvertex
  have hsum : ∑ i, (2 - incidentDegree h i) * m i ^ 2 =
      2 * (∑ i, m i ^ 2) - ∑ i, incidentDegree h i * m i ^ 2 := by
    simp only [sub_mul, sum_sub_distrib, mul_sum]
  rw [hsum] at hvertex
  unfold localEuler
  linarith

/-- Summing the stable-factor Euler identities gives `g₀ = 1 - q(b₀)`.
The input matrix is the Euler pairing of the stable dimensions. -/
theorem cycleDimension_eq_one_sub_euler [DecidableEq I]
    (e h : I → I → ℤ) (he : ∀ i j, e i j = (if i = j then 1 else 0) - h i j) :
    cycleDimension h = 1 - ∑ i, ∑ j, e i j := by
  simp_rw [he, sum_sub_distrib]
  simp [cycleDimension]
  ring

/-- The reciprocal dimension bound once the slice comparison and smaller-degree bound hold. -/
theorem reciprocal_dimension_bound (h : I → I → ℤ) (m : I → ℤ)
    (M D r : ℤ) (hh : ∀ i j, 0 ≤ h i j)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ M) (hd : ∀ i, 2 ≤ incidentDegree h i)
    (hr : r = 1 - localEuler h m) (hg : cycleDimension h ≤ D) :
    r ≤ 1 + M ^ 2 * (D - 1) := by
  have hb := localEuler_lower_bound h m M hh hm hd
  have hp := mul_le_mul_of_nonneg_left (sub_le_sub_right hg 1) (sq_nonneg M)
  nlinarith

end Quiver.RepSpace.Reduction
