/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Sign

/-!
# Lifting permutations of the labels other than a fixed label

A lift of a transposition lying in the designated subgroup at every label
it fixes gives lifts of all permutations of the remaining labels.
-/

public section

namespace MonoidHom

open Equiv

/-- Transport a lift of a transposition by conjugation and multiply the
resulting lifts to realize the full permutation group of the complement. -/
theorem lift_stabilizer_of_swap {G I : Type} [Group G] [Finite I] [DecidableEq I]
    (π : G →* Perm I) (hs : Function.Surjective π) (H : I → Subgroup G)
    (hconj : ∀ (g : G) (i : I) (u : G), u ∈ H i → g * u * g⁻¹ ∈ H (π g i))
    (τ : G) (ht : (π τ).IsSwap) (hτ : ∀ i, π τ i = i → τ ∈ H i)
    (x : I) (σ : Perm {i : I // i ≠ x}) :
    ∃ g ∈ H x, π g x = x ∧ ∀ i : {i : I // i ≠ x}, π g i.val = (σ i).val := by
  obtain ⟨a, b, hab, hswap⟩ := ht
  have hlift (y z : {i : I // i ≠ x}) (hyz : y ≠ z) :
      ∃ g ∈ H x, π g = swap y.val z.val := by
    have hne : y.val ≠ z.val := fun he ↦ hyz (Subtype.ext he)
    obtain ⟨p, hp⟩ := isConj_iff.mp (Perm.isConj_swap hab hne)
    obtain ⟨g, hg⟩ := hs p
    have hπ : π (g * τ * g⁻¹) = swap y.val z.val := by
      rw [map_mul, map_mul, map_inv, hswap, hg, hp]
    let i := (π g).symm x
    have hi : π g i = x := (π g).apply_symm_apply x
    have hfix : π τ i = i := by
      apply (π g).injective
      rw [hi]
      have he : π (g * τ * g⁻¹) x = x := by
        rw [hπ, swap_apply_of_ne_of_ne y.property.symm z.property.symm]
      change π g (π τ ((π g).symm x)) = x
      simpa only [map_mul, map_inv, Perm.mul_apply, Perm.inv_def] using he
    exact ⟨g * τ * g⁻¹, hi ▸ hconj g i τ (hτ i hfix), hπ⟩
  have hσ : ∃ g ∈ H x, π g = Perm.ofSubtype σ := by
    induction σ using Perm.swap_induction_on with
    | one => exact ⟨1, (H x).one_mem, by rw [map_one, map_one]⟩
    | swap_mul p y z hyz ih =>
      obtain ⟨u, hu, hπu⟩ := hlift y z hyz
      obtain ⟨v, hv, hπv⟩ := ih
      refine ⟨u * v, (H x).mul_mem hu hv, ?_⟩
      rw [map_mul, map_mul, hπu, hπv, Perm.ofSubtype_swap_eq]
  obtain ⟨g, hg, hπ⟩ := hσ
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hπ]
    exact Perm.ofSubtype_apply_of_not_mem σ (by simp)
  · simp_all

end MonoidHom
