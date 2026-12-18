/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Divisibility.Hom
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import AFPublic.Shared.RingTheory.MvPolynomial.SplitSlotFactors

/-! # Independent complements at points with a principal ideal of relations -/

public section

namespace MvPolynomial

/-- If the right coordinates are independent, a variable in the defining relation
can be removed from the left coordinates to leave an independent family. -/
theorem exists_independent_drop_left {k K I J : Type} [Field k] [Field K] [Algebra k K]
    {x : I → K} {y : J → K} {p : MvPolynomial (I ⊕ J) k} (hp : p ≠ 0)
    (hy : AlgebraicIndependent k y)
    (h : ∀ q, aeval (Sum.elim x y) q = 0 ↔ p ∣ q) :
    ∃ i : I, AlgebraicIndependent k (Sum.elim (fun j : {j : I // j ≠ i} ↦ x j) y) := by
  classical
  have hi : ∃ i : I, Sum.inl i ∈ p.vars := by
    by_contra hn
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p
      (Sum.inr : J → I ⊕ J) Sum.inr_injective (by
        rintro (i | j) hj
        · exact (hn ⟨i, hj⟩).elim
        · exact ⟨j, rfl⟩)
    have hz : aeval y q = 0 := by
      change aeval (Sum.elim x y ∘ (Sum.inr : J → I ⊕ J)) q = 0
      rw [← aeval_rename, hq]
      exact (h p).mpr dvd_rfl
    apply hp
    rw [← hq, algebraicIndependent_iff.mp hy q hz, map_zero]
  obtain ⟨i, hi⟩ := hi
  let e : {j : I // j ≠ i} ⊕ J → I ⊕ J := Sum.map Subtype.val id
  have he : Function.Injective e :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  refine ⟨i, algebraicIndependent_iff.mpr fun q hq ↦ ?_⟩
  have hd : p ∣ rename e q := by
    apply (h _).mp
    have hc : Sum.elim x y ∘ e = Sum.elim (fun j : {j : I // j ≠ i} ↦ x j) y := by
      ext (_ | _) <;> rfl
    rwa [aeval_rename, hc]
  by_contra hn
  have hr := (rename_eq_zero_iff_of_injective q he).not.mpr hn
  obtain ⟨j, _, hj⟩ := mem_vars_rename e q (vars_subset_of_dvd_of_ne_zero hd hr hi)
  rcases j with j | j
  · exact j.property (Sum.inl.inj hj)
  · contradiction

/-- If the left coordinates are independent, a variable in the defining relation
can be removed from the right coordinates to leave an independent family. -/
theorem exists_independent_drop_right {k K I J : Type} [Field k] [Field K] [Algebra k K]
    {x : I → K} {y : J → K} {p : MvPolynomial (I ⊕ J) k} (hp : p ≠ 0)
    (hx : AlgebraicIndependent k x)
    (h : ∀ q, aeval (Sum.elim x y) q = 0 ↔ p ∣ q) :
    ∃ i : J, AlgebraicIndependent k (Sum.elim (fun j : {j : J // j ≠ i} ↦ y j) x) := by
  let e := Equiv.sumComm J I
  let E := renameEquiv k e
  have hn : E.symm p ≠ 0 := fun h0 ↦ hp (E.symm.injective (h0.trans (map_zero E.symm).symm))
  refine exists_independent_drop_left (x := y) hn hx fun q ↦ ?_
  have he : Sum.elim x y ∘ e = Sum.elim y x := by
    ext (_ | _) <;> rfl
  calc
    aeval (Sum.elim y x) q = 0 ↔ aeval (Sum.elim x y) (E q) = 0 := by
      change aeval (Sum.elim y x) q = 0 ↔ aeval (Sum.elim x y) (rename e q) = 0
      rw [aeval_rename, he]
    _ ↔ p ∣ E q := h _
    _ ↔ E.symm p ∣ q := by
      simpa only [E.apply_symm_apply] using (map_dvd_iff E (a := E.symm p) (b := q))

end MvPolynomial
