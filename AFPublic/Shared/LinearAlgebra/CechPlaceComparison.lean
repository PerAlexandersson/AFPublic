/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Ideal.Maximal

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Comparing chart corrections with local denominators -/

public section

namespace CechCube

/-- A common chart correction is also a correction at a place covered by local denominators. -/
theorem place_correction {n : ℕ} {I k F : Type*} [Field k] [Field F] [Algebra k F]
    (A : I → Subalgebra k F) (h : I → Fin n → F) (S : Subring F)
    (hs : ∀ c, algebraMap k F c ∈ S) (u : Fin n → F)
    (hl : ∀ m : Ideal S, m.IsMaximal → ∃ i : I,
      (∀ z ∈ A i, ∃ d : S, d ∉ m ∧ (d : F) * z ∈ S) ∧
      ∀ j, ∃ d : S, d ∉ m ∧ (d : F) * (u j - h i j) ∈ S)
    (c : Fin n → k) (t : F) (ht : ∀ i, (∑ j, c j • h i j) - t ∈ A i) :
    (∑ j, c j • u j) - t ∈ S := by
  let z := (∑ j, c j • u j) - t
  have hloc (m : Ideal S) (hm : m.IsMaximal) : ∃ d : S, d ∉ m ∧ (d : F) * z ∈ S := by
    obtain ⟨i, hi, hu⟩ := hl m hm
    let B : Submodule k F :=
      { carrier := {a | ∃ d : S, d ∉ m ∧ (d : F) * a ∈ S}
        zero_mem' := ⟨1, (m.ne_top_iff_one).mp hm.ne_top, by simp only [mul_zero, S.zero_mem]⟩
        add_mem' := by
          intro a b ha hb
          obtain ⟨d, hd, hda⟩ := ha
          obtain ⟨e, he, heb⟩ := hb
          refine ⟨d * e, fun hp ↦ (hm.isPrime.mul_mem_iff_mem_or_mem.mp hp).elim hd he, ?_⟩
          change ((d * e : S) : F) * (a + b) ∈ S
          rw [Subring.coe_mul, show (d : F) * (e : F) * (a + b) =
            (e : F) * ((d : F) * a) + (d : F) * ((e : F) * b) by ring]
          exact S.add_mem (S.mul_mem e.property hda) (S.mul_mem d.property heb)
        smul_mem' := by
          intro v a ha
          obtain ⟨d, hd, hda⟩ := ha
          refine ⟨d, hd, ?_⟩
          rw [Algebra.smul_def, mul_left_comm]
          exact S.mul_mem (hs v) hda }
    have hb : (∑ j, c j • h i j) - t ∈ B := hi _ (ht i)
    have hsum : ∑ j, c j • (u j - h i j) ∈ B :=
      B.sum_mem fun j _ ↦ B.smul_mem (c j) (hu j)
    have hz : z = ((∑ j, c j • h i j) - t) + ∑ j, c j • (u j - h i j) := by
      simp only [z, smul_sub, Finset.sum_sub_distrib]
      abel
    change z ∈ B
    rw [hz]
    exact B.add_mem hb hsum
  let D : Ideal S :=
    { carrier := {d | (d : F) * z ∈ S}
      zero_mem' := by
        change (0 : F) * z ∈ S
        rw [zero_mul]
        exact S.zero_mem
      add_mem' := by
        intro a b ha hb
        change ((a + b : S) : F) * z ∈ S
        rw [Subring.coe_add, add_mul]
        exact S.add_mem ha hb
      smul_mem' := by
        intro a b hb
        change ((a * b : S) : F) * z ∈ S
        rw [Subring.coe_mul, mul_assoc]
        exact S.mul_mem a.property hb }
  have hD : D = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal D hn
    obtain ⟨d, hd, hdz⟩ := hloc m hm
    exact hd (hle hdz)
  have h1 : (1 : S) ∈ D := by
    rw [hD]
    exact Submodule.mem_top
  change (1 : F) * z ∈ S at h1
  simpa only [one_mul] using h1

end CechCube
