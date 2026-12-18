/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorRank

/-!
# An extra orthogonal column forces a fifth section

An extra column that pairs nontrivially with an annihilator of the existing columns increases
their rank. Orthogonality then bounds the sum of the two resulting ranks.
-/

public section

namespace Quiver.RepSpace

/-- Two orthogonal systems of rank at least two require at least five terms if one system admits
an independent extra column orthogonal to the other system. -/
theorem five_le_of_extra_column {ι k X Y : Type*} [Fintype ι] [Field k]
    (f : ι → X → k) (g : ι → Y → k) (hf : 2 ≤ Module.finrank k (rowSpan f))
    (hg : 2 ≤ Module.finrank k (rowSpan g)) (h : ∀ x y, ∑ i, f i x * g i y = 0)
    (u v : ι → k) (hv : ∀ x, ∑ i, f i x * v i = 0) (hu : ∀ y, ∑ i, u i * g i y = 0)
    (hne : ∑ i, u i * v i ≠ 0) : 5 ≤ Fintype.card ι := by
  let g' : ι → Option Y → k := fun i => Option.elim' (v i) (g i)
  let P := Fintype.linearCombination k u
  have hker : columnSpan g ≤ LinearMap.ker P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa only [P, Fintype.linearCombination_apply, smul_eq_mul, mul_comm] using hu y
  have hvnot : v ∉ columnSpan g := by
    intro hmem
    apply hne
    have hzero := LinearMap.mem_ker.mp (hker hmem)
    simpa only [P, Fintype.linearCombination_apply, smul_eq_mul, mul_comm] using hzero
  have hle : columnSpan g ≤ columnSpan g' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (some y))
  have hv' : v ∈ columnSpan g' := Submodule.subset_span (Set.mem_range_self none)
  have hlt : columnSpan g < columnSpan g' :=
    lt_of_le_of_ne hle fun he => hvnot (he.symm ▸ hv')
  let : FiniteDimensional k (rowSpan g) := FiniteDimensional.span_of_finite k (Set.finite_range g)
  let : FiniteDimensional k (rowSpan g') := FiniteDimensional.span_of_finite k (Set.finite_range g')
  have hrank := Submodule.finrank_lt_finrank_of_lt hlt
  rw [← finrank_span_range_eq_finrank_span_range_flip g,
    ← finrank_span_range_eq_finrank_span_range_flip g'] at hrank
  have horth : ∀ x y, ∑ i, f i x * g' i y = 0 := by
    intro x y
    cases y with
    | none => exact hv x
    | some y => exact h x y
  have hdim := rank_add_rank_le_card_of_orthogonal f g' horth
  lia

end Quiver.RepSpace
