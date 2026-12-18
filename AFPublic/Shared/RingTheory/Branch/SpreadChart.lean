/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

/-! # Finite coefficient conditions on a curve chart -/

public section

namespace Subalgebra

open Derivation Derivation.LineFrame

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
  {L : Subalgebra K F} {P Q : Subalgebra K F → Prop}

/-- It suffices to retain finitely many elements of the local ring to ensure
the given property on a chart. -/
@[expose] def Spreads (L : Subalgebra K F) (P : Subalgebra K F → Prop) : Prop :=
  ∃ S : Set F, S.Finite ∧ S ⊆ L ∧ ∀ B : Subalgebra K F, S ⊆ B → P B

theorem Spreads.and (h : L.Spreads P) (h' : L.Spreads Q) :
    L.Spreads (fun B ↦ P B ∧ Q B) := by
  obtain ⟨S, hs, hu, hp⟩ := h
  obtain ⟨T, ht, hv, hq⟩ := h'
  exact ⟨S ∪ T, hs.union ht, Set.union_subset hu hv,
    fun B hb ↦ ⟨hp B (Set.Subset.trans Set.subset_union_left hb),
      hq B (Set.Subset.trans Set.subset_union_right hb)⟩⟩

theorem Spreads.all {I : Type} [Finite I] {p : I → Subalgebra K F → Prop}
    (h : ∀ i, L.Spreads (p i)) : L.Spreads (fun B ↦ ∀ i, p i B) := by
  choose S hs hu hp using h
  exact ⟨⋃ i, S i, Set.finite_iUnion hs, Set.iUnion_subset hu,
    fun B hb i ↦ hp i B (Set.Subset.trans (Set.subset_iUnion S i) hb)⟩

theorem Spreads.mem {x : F} (h : x ∈ L) : L.Spreads (fun B ↦ x ∈ B) :=
  ⟨{x}, Set.finite_singleton x, Set.singleton_subset_iff.mpr h,
    fun _ hb ↦ Set.singleton_subset_iff.mp hb⟩

theorem Spreads.chart_mem {U : Subring E} {x : E} (h : x ∈ chart L U) :
    L.Spreads (fun B ↦ x ∈ chart B U) := by
  obtain ⟨I, _, a, u, he⟩ := chart_expansion L U h
  refine ⟨Set.range (fun i ↦ (a i : F)), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (a i).property
  intro B hb
  rw [he]
  exact (chart B U).sum_mem fun i _ ↦ (chart B U).mul_mem
    (Subring.subset_closure (Or.inl ⟨_, hb (Set.mem_range_self i), rfl⟩))
    (Subring.subset_closure (Or.inr (u i).property))

theorem Spreads.compatible {U : Subring E} {G H : LineFrame E}
    (h : G.Compatible H (chart L U)) : L.Spreads (fun B ↦ G.Compatible H (chart B U)) :=
  (Spreads.all fun i ↦ Spreads.all fun j ↦ Spreads.chart_mem (h.1 i j)).and
    (Spreads.all fun j ↦ Spreads.all fun i ↦ Spreads.chart_mem (h.2 j i))

end Subalgebra
