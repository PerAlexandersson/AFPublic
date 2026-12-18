/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Maximal

/-! # Transferring a column generator to another branch -/

public section

namespace Subring

/-- If all ratios relative to a column entry are regular at a branch, primitivity
forces that entry of the scaled column to be outside the maximal ideal. -/
theorem generator_transfer {F I : Type} [Field F] [Fintype I] (D : Subring F)
    (m : Ideal D) [m.IsMaximal] (w : I → F) (c : F) (hw : ∀ i, c * w i ∈ D)
    (hr : ∃ r : I → F, (∀ i, r i ∈ D) ∧ ∑ i, r i * (c * w i) = 1)
    (l : I) (hl : w l ≠ 0) (h : ∀ i, ∃ d ∉ m, (d : F) * (w i / w l) ∈ D) :
    ∃ z : D, (z : F) = c * w l ∧ z ∉ m := by
  obtain ⟨r, hr, hsum⟩ := hr
  let z (i : I) : D := ⟨c * w i, hw i⟩
  let b (i : I) : D := ⟨r i, hr i⟩
  refine ⟨z l, rfl, fun hz ↦ ?_⟩
  have hm (i : I) : z i ∈ m := by
    obtain ⟨d, hd, hdi⟩ := h i
    let a : D := ⟨(d : F) * (w i / w l), hdi⟩
    have he : d * z i = a * z l := by
      apply Subtype.ext
      change (d : F) * (c * w i) = ((d : F) * (w i / w l)) * (c * w l)
      calc
        _ = (d : F) * (c * ((w i / w l) * w l)) := by rw [div_mul_cancel₀ _ hl]
        _ = _ := by ac_rfl
    have hprod : d * z i ∈ m := he.symm ▸ m.mul_mem_left a hz
    exact ((inferInstance : m.IsMaximal).isPrime.mem_or_mem hprod).resolve_left hd
  have hone : ∑ i, b i * z i = 1 := by
    apply Subtype.ext
    change D.subtype (∑ i, b i * z i) = D.subtype 1
    rw [map_sum, map_one]
    simpa only [map_mul, Subring.subtype_apply] using hsum
  have hmone : (1 : D) ∈ m := hone ▸ m.sum_mem (fun i _ ↦ m.mul_mem_left (b i) (hm i))
  exact (inferInstance : m.IsMaximal).ne_top ((Ideal.eq_top_iff_one m).mpr hmone)

end Subring
