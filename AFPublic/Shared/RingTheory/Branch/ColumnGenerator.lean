/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.ByContra

/-! # Choosing a generator of a primitive column at a branch -/

public section

namespace Subalgebra

/-- A primitive column has an entry invertible at the branch. Ratios relative to this
entry have denominators outside the contracted branch ideal. -/
theorem column_generator {K F I : Type} [Field K] [Field F] [Algebra K F] [Fintype I]
    (A : Subalgebra K F) (D : Subring F) (g : A →+* D) (hg : ∀ a, (g a : F) = a)
    (hc : ∀ z : D, ∃ d : A, IsUnit (g d) ∧ (d : F) * z ∈ A)
    (m : Ideal D) [m.IsMaximal] (w : I → F) (c : F) (hw : ∀ i, c * w i ∈ D)
    (hr : ∃ r : I → F, (∀ i, r i ∈ D) ∧ ∑ i, r i * (c * w i) = 1) :
    ∃ l, w l ≠ 0 ∧ (∃ z : D, (z : F) = c * w l ∧ z ∉ m) ∧
      ∀ i, ∃ a : A, a ∉ m.comap g ∧ (a : F) * (w i / w l) ∈ A := by
  obtain ⟨r, hr, hsum⟩ := hr
  let z (i : I) : D := ⟨c * w i, hw i⟩
  let b (i : I) : D := ⟨r i, hr i⟩
  have hs : ∑ i, b i * z i = 1 := by
    apply Subtype.ext
    change D.subtype (∑ i, b i * z i) = D.subtype 1
    rw [map_sum, map_one]
    simpa only [map_mul, Subring.subtype_apply] using hsum
  have hnot : ∃ l, z l ∉ m := by
    by_contra! h
    have hmem : (∑ i, b i * z i) ∈ m := m.sum_mem fun i _ ↦ m.mul_mem_left _ (h i)
    rw [hs] at hmem
    exact (inferInstance : m.IsMaximal).ne_top ((Ideal.eq_top_iff_one m).mpr hmem)
  obtain ⟨l, hl⟩ := hnot
  have hwl : w l ≠ 0 := by
    intro h
    have hz : z l = 0 := Subtype.ext (by change c * w l = 0; rw [h, mul_zero])
    exact hl (hz.symm ▸ m.zero_mem)
  obtain ⟨e, he, hel⟩ := hc (z l)
  let q : A := ⟨(e : F) * (z l : F), hel⟩
  have hq : g q ∉ m := by
    have heq : g q = g e * z l := by
      apply Subtype.ext
      change (g q : F) = (g e : F) * (z l : F)
      rw [hg q, hg e]
    rw [heq, m.unit_mul_mem_iff_mem he]
    exact hl
  refine ⟨l, hwl, ⟨z l, rfl, hl⟩, ?_⟩
  intro i
  obtain ⟨d, hd, hdi⟩ := hc (z i)
  refine ⟨d * q, ?_, ?_⟩
  · change g (d * q) ∉ m
    rw [map_mul, m.unit_mul_mem_iff_mem hd]
    exact hq
  · have hcancel : (c * w l) * (w i / w l) = c * w i := by
      rw [mul_assoc, ← mul_div_assoc, mul_comm (w l) (w i), mul_div_cancel_right₀ _ hwl]
    have hprod : ((d * q : A) : F) * (w i / w l) = (e : F) * ((d : F) * (z i : F)) := by
      change (d : F) * ((e : F) * (c * w l)) * (w i / w l) = (e : F) * ((d : F) * (c * w i))
      rw [← hcancel]
      ac_rfl
    rw [hprod]
    exact A.mul_mem e.property hdi

end Subalgebra
