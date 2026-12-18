/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameContraction
import Mathlib.Tactic

/-! # Compatibility of contracted ideals on overlaps -/

public section

namespace Derivation.LineFrame

variable {E : Type} [Field E] {S T U V W P : Subring E} {A A' B B' : LineFrame E}

/-- A common denominator for a finite collection. We keep track separately of the
ring containing the denominators and the ring where their inverses must lie. -/
theorem clear_family {ι : Type} [Finite ι] (S T W : Subring E) (hst : S ≤ T)
    (x : ι → E) (hx : ∀ i, ∃ d ∈ S, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x i ∈ T) :
    ∃ d ∈ S, d ≠ 0 ∧ d⁻¹ ∈ W ∧ ∀ i, d * x i ∈ T := by
  classical
  let := Fintype.ofFinite ι
  choose d hd hn hw ht using hx
  refine ⟨∏ i, d i, S.prod_mem fun i _ ↦ hd i,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i, ?_, ?_⟩
  · rw [← Finset.prod_inv_distrib]
    exact W.prod_mem fun i _ ↦ hw i
  · intro i
    rw [← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i), mul_assoc]
    exact T.mul_mem (hst (S.prod_mem fun j _ ↦ hd j)) (ht i)

/-- The overlap rings on the integral and generic fibers are obtained by inverting
the same elements, for example a parameter on the affine line. -/
structure Overlap (S T W P : Subring E) : Prop where
  incl : S ≤ T
  base : S ≤ W
  generic : T ≤ P
  integral : ∀ x ∈ W, ∃ d ∈ S, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ S
  fraction : ∀ x ∈ P, ∃ d ∈ S, d ≠ 0 ∧ d⁻¹ ∈ W ∧ d * x ∈ T

theorem Contracts.dual_overlap (h : A.Contracts A' S T) (o : Overlap S T W P)
    (x : E) (hx : x ∈ W) (hz : ∀ i, A.z i * x ∈ P) (j : Fin A'.n) :
    A'.z j * x ∈ W := by
  obtain ⟨d, hd, hn, hw, hdx⟩ := o.integral x hx
  obtain ⟨e, he, hen, hew, hez⟩ := clear_family S T W o.incl
    (fun i ↦ A.z i * x) (fun i ↦ o.fraction _ (hz i))
  have hm := h.dual (e * (d * x)) (S.mul_mem he hdx) (fun i ↦ by
    convert T.mul_mem (o.incl hd) (hez i) using 1
    ring) j
  have hc : (d⁻¹ * e⁻¹) * (A'.z j * (e * (d * x))) = A'.z j * x := by
    field_simp
  rw [← hc]
  exact W.mul_mem (W.mul_mem hw hew) (o.base hm)

private theorem pair_on_overlap (a : A.Contracts A' S T) (b : B.Contracts B' U V)
    (o : Overlap S T W P) (u : Overlap U V W P) (hab : A.Compatible B P)
    (i : Fin A'.n) (j : Fin B'.n) : A'.z i * B'.w j ∈ W := by
  apply a.dual_overlap o _ (u.base (b.integral j)) _ i
  intro l
  have he : A.z l * B'.w j =
      ∑ r, (A.z l * B.w r) * (B.z r * B'.w j) := by
    calc
      _ = (A.z l * B'.w j) * ∑ r, B.w r * B.z r := by rw [B.unit, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [he]
  exact P.sum_mem fun r _ ↦ P.mul_mem (hab.1 l r) (u.generic (b.generic.1 r j))

/-- Contraction commutes with restriction to the common open. -/
theorem Contracts.compatible (a : A.Contracts A' S T) (b : B.Contracts B' U V)
    (o : Overlap S T W P) (u : Overlap U V W P) (hab : A.Compatible B P) :
    A'.Compatible B' W :=
  ⟨pair_on_overlap a b o u hab, pair_on_overlap b a u o ⟨hab.2, hab.1⟩⟩

end Derivation.LineFrame
