/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Invariant submodules for Euler operators

When the eigenvectors with natural-number eigenvalues span the ambient space,
every invariant submodule is spanned by the eigenvectors it contains.
-/

public section

namespace LinearMap

open Module.End
open scoped BigOperators

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- A finite sum of distinct eigenspace components in an invariant submodule
has every component in that submodule. -/
private theorem eigensummands_mem (E : V →ₗ[k] V) (S : Submodule k V)
    (hS : ∀ v ∈ S, E v ∈ S) (s : Finset ℕ) (u : ∀ i : ℕ, eigenspace E (i : k))
    (hs : ∑ i ∈ s, (u i : V) ∈ S) : ∀ i ∈ s, (u i : V) ∈ S := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert n s hn ih =>
    have he (i : ℕ) : E (u i) = (i : k) • (u i : V) :=
      mem_eigenspace_iff.mp (u i).property
    have hw : ∑ i ∈ s, ((i : k) - (n : k)) • (u i : V) ∈ S := by
      have hm := S.sub_mem (hS _ hs) (S.smul_mem (n : k) hs)
      rw [Finset.sum_insert hn, map_add, smul_add, he n, add_sub_add_left_eq_sub,
        map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hm
      simpa only [he, sub_smul] using hm
    let w (i : ℕ) : eigenspace E (i : k) := ((i : k) - (n : k)) • u i
    have hm : ∀ i ∈ s, ((i : k) - (n : k)) • (u i : V) ∈ S := ih w hw
    have hu : ∀ i ∈ s, (u i : V) ∈ S := by
      intro i hi
      have hne : (i : k) - (n : k) ≠ 0 := sub_ne_zero.mpr <|
        Nat.cast_injective.ne (fun h ↦ hn (h ▸ hi))
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
        S.smul_mem ((i : k) - (n : k))⁻¹ (hm i hi)
    have hun : (u n : V) ∈ S := by
      have hd := S.sub_mem hs (S.sum_mem hu)
      rwa [Finset.sum_insert hn, add_sub_cancel_right] at hd
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hun
    · exact hu i hi

/-- An invariant submodule lies in any submodule containing all its
natural-number eigenvectors. -/
theorem le_of_nat_eigenvectors (E : V →ₗ[k] V) (S T : Submodule k V)
    (hS : ∀ v ∈ S, E v ∈ S)
    (hspan : ∀ v : V, v ∈ Submodule.span k {v | ∃ n : ℕ, E v = n • v})
    (hST : ∀ v ∈ S, (∃ n : ℕ, E v = n • v) → v ∈ T) : S ≤ T := by
  intro v hv
  have hle : Submodule.span k {v | ∃ n : ℕ, E v = n • v} ≤
      ⨆ n : ℕ, eigenspace E (n : k) := by
    apply Submodule.span_le.mpr
    rintro u ⟨n, hn⟩
    exact Submodule.mem_iSup_of_mem n (mem_eigenspace_iff.mpr (by
      rwa [Nat.cast_smul_eq_nsmul k]))
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup _ (hle (hspan v))
  obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  have hu := eigensummands_mem E S hS s u hv
  exact T.sum_mem fun i hi ↦ hST _ (hu i hi) ⟨i, by
    simpa only [Nat.cast_smul_eq_nsmul k] using mem_eigenspace_iff.mp (u i).property⟩

/-- An operator spanned by its natural-number eigenvectors has trivial
eigenspace at `-1`. -/
theorem eq_zero_of_euler_add (E : V →ₗ[k] V)
    (hspan : ∀ v : V, v ∈ Submodule.span k {v | ∃ n : ℕ, E v = n • v})
    {v : V} (hv : E v + v = 0) : v = 0 := by
  let S := eigenspace E (-1 : k)
  have hS (u : V) (hu : u ∈ S) : E u ∈ S := by
    rw [mem_eigenspace_iff.mp hu]
    exact S.smul_mem _ hu
  have hST (u : V) (hu : u ∈ S) (he : ∃ n : ℕ, E u = n • u) :
      u ∈ (⊥ : Submodule k V) := by
    obtain ⟨n, hn⟩ := he
    have hz : E u + u = 0 := by rw [mem_eigenspace_iff.mp hu, neg_one_smul, neg_add_cancel]
    have hd : (↑(n + 1) : k) • u = 0 := by
      simpa only [hn, Nat.cast_succ, add_smul, one_smul, Nat.cast_smul_eq_nsmul k] using hz
    exact (Submodule.mem_bot k).mpr ((smul_eq_zero.mp hd).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have hvS : v ∈ S := mem_eigenspace_iff.mpr (by rwa [neg_one_smul, eq_neg_iff_add_eq_zero])
  exact (Submodule.mem_bot k).mp (le_of_nat_eigenvectors E S ⊥ hS hspan hST hvS)

end LinearMap
