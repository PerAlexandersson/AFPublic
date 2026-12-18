/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Logarithmic values of first jets on fractions -/

public section

namespace ParameterCurve

variable {E R : Type} [Field E] [Field R] {C : Subring E}

/-- A first jet on the chart assigns a logarithmic value to a fraction once both
its numerator and denominator have nonzero values at the mark. -/
@[expose] def HasLog (J : C →+* DualNumber R) (x : E) (v : R) : Prop :=
  ∃ a b : C, (a : E) = x * (b : E) ∧ (J a).fst ≠ 0 ∧ (J b).fst ≠ 0 ∧
    (J a).snd / (J a).fst - (J b).snd / (J b).fst = v

private theorem log_mul (a b : DualNumber R) (ha : a.fst ≠ 0) (hb : b.fst ≠ 0) :
    (a * b).snd / (a * b).fst = a.snd / a.fst + b.snd / b.fst := by
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, add_div, mul_div_mul_left _ _ ha,
    mul_div_mul_right _ _ hb, add_comm]

/-- Cross multiplication makes the logarithmic value independent of the chosen fraction. -/
theorem HasLog.unique {J : C →+* DualNumber R} {x : E} {v w : R}
    (hx : HasLog J x v) (hy : HasLog J x w) : v = w := by
  obtain ⟨a, b, hab, ha, hb, hv⟩ := hx
  obtain ⟨c, d, hcd, hc, hd, hw⟩ := hy
  have he : a * d = c * b := by
    apply Subtype.ext
    change (a : E) * (d : E) = (c : E) * (b : E)
    rw [hab, hcd, mul_assoc, mul_assoc, mul_comm (b : E) (d : E)]
  have hj : J a * J d = J c * J b := by rw [← map_mul, ← map_mul, he]
  have hlog : (J a * J d).snd / (J a * J d).fst = (J c * J b).snd / (J c * J b).fst :=
    congrArg (fun q : DualNumber R ↦ q.snd / q.fst) hj
  rw [log_mul _ _ ha hd, log_mul _ _ hc hb] at hlog
  rw [← hv, ← hw, sub_eq_sub_iff_add_eq_add]
  exact hlog

/-- Logarithmic values add on products of fractions. -/
theorem HasLog.mul {J : C →+* DualNumber R} {x y : E} {v w : R}
    (hx : HasLog J x v) (hy : HasLog J y w) : HasLog J (x * y) (v + w) := by
  obtain ⟨a, b, hab, ha, hb, hv⟩ := hx
  obtain ⟨c, d, hcd, hc, hd, hw⟩ := hy
  refine ⟨a * c, b * d, ?_, ?_, ?_, ?_⟩
  · change (a : E) * (c : E) = (x * y) * ((b : E) * (d : E))
    rw [hab, hcd, mul_mul_mul_comm]
  · rw [map_mul, TrivSqZeroExt.fst_mul]
    exact mul_ne_zero ha hc
  · rw [map_mul, TrivSqZeroExt.fst_mul]
    exact mul_ne_zero hb hd
  · rw [map_mul, map_mul, log_mul _ _ ha hc, log_mul _ _ hb hd, add_sub_add_comm, hv, hw]

/-- The constant fraction one has logarithmic value zero. -/
theorem HasLog.one (J : C →+* DualNumber R) : HasLog J 1 0 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

/-- The logarithmic value of a finite product is the sum of the values of its factors. -/
theorem HasLog.prod {J : C →+* DualNumber R} {I : Type} [Fintype I] {x : I → E} {v : I → R}
    (h : ∀ i, HasLog J (x i) (v i)) : HasLog J (∏ i, x i) (∑ i, v i) := by
  classical
  have hs (s : Finset I) : HasLog J (∏ i ∈ s, x i) (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using HasLog.one J
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (h i).mul ih
  exact hs Finset.univ

end ParameterCurve
