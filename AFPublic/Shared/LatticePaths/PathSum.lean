/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LatticePaths.Complete
public import AFPublic.Shared.LatticePaths.Grid

/-!
# Path sums are complete homogeneous polynomials

The weighted sum over the lattice paths from `u` to `v` (weight `w y` on an east step at height
`y`) is `h_{v₁ - u₁}(w_{u₂}, …, w_{v₂})` (`LatticePath.sum_weight_eq_hRange`): a path corresponds
to the multiset of the heights of its east steps.
-/

public section

open Finset

namespace LatticePath

variable {W H : ℕ}

theorem sum_weight_eq_hRange {R : Type*} [CommSemiring R] (w : ℕ → R) (u v : Grid W H)
    (inst : Fintype (Quiver.Path u v)) (hx : (u.1 : ℕ) ≤ v.1) (hy : (u.2 : ℕ) ≤ v.2) :
    ∑ p ∈ @univ _ inst, ((eastHeights p).map w).prod =
      hRange w (v.1 - u.1) u.2 v.2 := by
  classical
  rw [hRange]
  refine sum_bij (fun p _ => (⟨(eastHeights p : Multiset ℕ), by
      simp [length_eastHeights]⟩ : Sym ℕ (v.1 - u.1))) ?_ ?_ ?_ ?_
  · intro p _
    refine mem_sym_iff.2 fun y hy' => ?_
    have := (valid_toLPath p).2.2.2.2 y (by simpa [toLPath] using hy')
    simpa [toLPath] using this
  · intro p _ q _ h
    apply eastHeights_injective
    have h' : (eastHeights p : Multiset ℕ) = eastHeights q := congrArg Subtype.val h
    rw [Multiset.coe_eq_coe] at h'
    exact List.Perm.eq_of_pairwise' (valid_toLPath p).2.2.2.1 (valid_toLPath q).2.2.2.1 h'
  · intro s hs
    rw [mem_sym_iff] at hs
    set L := (s : Multiset ℕ).sort (· ≤ ·)
    have hL : (⟨u.1, u.2, v.1, v.2, L⟩ : LPath).Valid := by
      refine ⟨hx, hy, ?_, Multiset.pairwise_sort _ _, fun y hy' => ?_⟩
      · simp only [L, Multiset.length_sort]
        exact s.2
      · have := hs y ((Multiset.mem_sort _).1 hy')
        exact mem_Icc.1 this
    obtain ⟨p, hp⟩ := exists_path u v L hL
    refine ⟨p, mem_univ _, ?_⟩
    apply Subtype.ext
    simp only [hp, L]
    exact Multiset.sort_eq _ _
  · intro p _
    simp

end LatticePath
