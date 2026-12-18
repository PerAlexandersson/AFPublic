/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.CutSet
public import AFPublic.Shared.Combinatorics.LatticePoints.RoundingCount
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Finitely many compressed counting functions

The counting functions `N ↦ modCount (cutSet T) S N` of small systems `T` and `{-1, 0, 1}`-valued
lattice conditions `S` with at most `k` points at level `1` form a finite set, provided there are
finitely many box-bounded small cut sets with at most `k` integral points.

## Main declarations

* `LatticeCount.ncard_intPoints_le_modCount_one`: integral points inject into `modSet Q S 1`.
* `LatticeCount.finite_modCount_functions_of`: the finiteness statement, conditional on the
  finiteness of the family of cut sets (`finite_cutSets`).
-/

public section

open scoped Pointwise

namespace LatticeCount

variable {d : ℕ}

theorem ncard_intPoints_le_modCount_one {Q : Set (Fin d → ℚ)} {S : Set (Fin d → ℤ)}
    (hfin : (modSet Q S 1).Finite) : (intPoints Q).ncard ≤ modCount Q S 1 := by
  refine Set.ncard_le_ncard_of_injOn (fun z i => (z i : ℚ)) ?_ ?_ hfin
  · intro z hz
    refine ⟨by rw [Nat.cast_one, one_smul]; exact hz, fun s _ => ?_⟩
    exact ⟨∑ i, s i * z i, by push_cast; rfl⟩
  · intro z _ w _ h
    funext i
    have := congrFun h i
    simpa using this

/-- Finiteness of the counting functions, given finiteness of the relevant cut sets. -/
theorem finite_modCount_functions_of
    (hcut : ∀ d L k : ℕ, {Q : Set (Fin d → ℚ) | ∃ T, IsSmallSystem L T ∧ Q = cutSet T ∧
      IsBoxBounded Q ∧ (intPoints Q).ncard ≤ k}.Finite) (d L k : ℕ) :
    {g : ℕ+ → ℕ | ∃ (T : Set ((Fin d → ℤ) × ℤ)) (S : Set (Fin d → ℤ)),
      IsSmallSystem L T ∧ (∀ s ∈ S, ∀ i, |s i| ≤ 1) ∧ IsBoxBounded (cutSet T) ∧
      (modSet (cutSet T) S 1).Finite ∧ (g = fun N : ℕ+ => modCount (cutSet T) S N) ∧
      g 1 ≤ k}.Finite := by
  have hS : {s : Fin d → ℤ | ∀ i, |s i| ≤ 1}.Finite := by
    have : {s : Fin d → ℤ | ∀ i, |s i| ≤ 1} = Set.pi Set.univ (fun _ => Set.Icc (-1 : ℤ) 1) := by
      grind
    rw [this]
    exact Set.Finite.pi fun _ => Set.finite_Icc _ _
  have himg := ((hcut d L k).prod hS.finite_subsets).image
    (fun p : Set (Fin d → ℚ) × Set (Fin d → ℤ) => fun N : ℕ+ => modCount p.1 p.2 N)
  refine himg.subset ?_
  rintro g ⟨T, S, hT, hSs, hbox, hfin, rfl, hk⟩
  refine ⟨(cutSet T, S), ⟨⟨T, hT, rfl, hbox, ?_⟩, hSs⟩, rfl⟩
  exact (ncard_intPoints_le_modCount_one hfin).trans hk

end LatticeCount
