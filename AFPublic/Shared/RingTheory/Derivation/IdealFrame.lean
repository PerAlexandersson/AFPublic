/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.RingTheory.Ideal.Maximal

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A line frame for an ideal with local generators -/

public section

namespace Derivation.LineFrame

/-- Local ideal generators and denominators give a finite presentation of the identity. -/
theorem exists_of_locally_principal {E : Type} [Field E] (S : Subring E) (I : Ideal S)
    (hi : I ≠ ⊥) (hl : ∀ m : Ideal S, m.IsMaximal → ∃ x ∈ I, ∃ d ∉ m,
      ∀ y ∈ I, d * y ∈ Ideal.span {x}) :
    ∃ A : LineFrame E, (∀ i, ∃ x ∈ I, A.w i = (x : E)) ∧
      ∀ j, ∀ y ∈ I, A.z j * (y : E) ∈ S := by
  classical
  let T : Set S := {d | ∃ x ∈ I, x ≠ 0 ∧ ∀ y ∈ I, d * y ∈ Ideal.span {x}}
  have hT : Ideal.span T = ⊤ := by
    by_contra ht
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ ht
    obtain ⟨x, hx, d, hd, hmul⟩ := hl m hm
    have hd0 : d ≠ 0 := fun he ↦ hd (he.symm ▸ m.zero_mem)
    obtain ⟨y, hy, hy0⟩ := I.ne_bot_iff.mp hi
    have hx0 : x ≠ 0 := by
      intro he
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hmul y hy)
      apply mul_ne_zero hd0 hy0
      rw [← hq, he, mul_zero]
    exact hd (hle (Ideal.subset_span (show d ∈ T from ⟨x, hx, hx0, hmul⟩)))
  have hm : (1 : S) ∈ Submodule.span S (Set.range (Subtype.val : T → S)) := by
    rw [Subtype.range_coe]
    change (1 : S) ∈ Ideal.span T
    rw [hT]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let n := Fintype.card ↥a.support
  let e : Fin n ≃ ↥a.support := (Fintype.equivFin (↥a.support)).symm
  let d (i : Fin n) : T := (e i).val
  have hsum : ∑ i : Fin n, a (d i) * (d i).val = (1 : S) := by
    rw [← ha, Finsupp.sum]
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact e.sum_comp fun j : ↥a.support ↦ a j * (j.val : S)
  have hlocal (i : Fin n) :
      ∃ x ∈ I, x ≠ 0 ∧ ∀ y ∈ I, (d i).val * y ∈ Ideal.span {x} := (d i).property
  choose x hx hx0 hdiv using hlocal
  have hxE (i : Fin n) : (x i : E) ≠ 0 := fun he ↦ hx0 i (Subtype.ext he)
  let w (i : Fin n) : E := x i
  let z (i : Fin n) : E := ((a (d i) * (d i).val : S) : E) / w i
  have hwz (i : Fin n) : w i * z i = ((a (d i) * (d i).val : S) : E) := by
    change (x i : E) * (((a (d i) * (d i).val : S) : E) / (x i : E)) = _
    rw [mul_comm, div_mul_cancel₀ _ (hxE i)]
  refine ⟨⟨n, w, z, ?_⟩, fun i ↦ ⟨x i, hx i, rfl⟩, fun j y hy ↦ ?_⟩
  · simp only [hwz]
    simpa only [map_sum, map_one, Subring.subtype_apply] using congrArg S.subtype hsum
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hdiv j y hy)
    have hqE : (q : E) * (x j : E) = ((d j).val : E) * (y : E) :=
      congrArg (fun r : S ↦ (r : E)) hq
    have he : z j * (y : E) = ((a (d j) * q : S) : E) := by
      change (((a (d j) * (d j).val : S) : E) / (x j : E)) * (y : E) = _
      rw [div_mul_eq_mul_div, div_eq_iff (hxE j)]
      simpa only [Subring.coe_mul, mul_assoc] using
        congrArg (fun r : E ↦ (a (d j) : E) * r) hqE.symm
    rw [he]
    exact (a (d j) * q).property

end Derivation.LineFrame
