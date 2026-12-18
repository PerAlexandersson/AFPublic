/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# The permutation argument in the mixed trace identity

## Main declarations

* `Fintype.eq_zero_of_permuted_sum`: the transposition argument for a single tuple.
* `Submodule.eq_bot_of_symmetric_mixed_trace`: a nonconstant coefficient row detects a
  permutation-invariant sum-zero vector subspace.
* `LinearMap.finrank_range_prod_of_ker_eq`: ordered kernels give the three equal ranks.

See Section 9.2 of the LR guide and `quotients-lemma-1` in companion db2319f.
-/

public section

noncomputable section

/-- A nonconstant weight row detects a nonzero sum-zero tuple in some ordering.
Subtracting the two sums differing by a transposition isolates a single difference. -/
theorem Fintype.eq_zero_of_permuted_sum {k V ι : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Fintype ι] [Nonempty ι]
    (l : ι → k) (x : ι → V) (hne : ∃ i j, l i ≠ l j) (hs : ∑ i, x i = 0)
    (h : ∀ π : Equiv.Perm ι, ∑ i, l i • x (π i) = 0) : x = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := hne
  have hidx : i ≠ j := fun he ↦ hij (congrArg l he)
  have heq (π : Equiv.Perm ι) : x (π i) = x (π j) := by
    let f (a : ι) := l a • x (π a) - l a • x (π (Equiv.swap i j a))
    have ht : ∑ a ∈ ({i, j} : Finset ι), f a = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · unfold f
        rw [Finset.sum_sub_distrib, h π, show (∑ a, l a • x (π (Equiv.swap i j a))) = 0 from
          h ((Equiv.swap i j).trans π), sub_zero]
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [f, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
    have hz : (l i - l j) • (x (π i) - x (π j)) = 0 := by
      rw [← ht, Finset.sum_pair hidx]
      simp only [f, Equiv.swap_apply_left, Equiv.swap_apply_right, sub_smul, smul_sub]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij))
  have hconst (a : ι) : x a = x j := by
    by_cases ha : a = j
    · rw [ha]
    simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hidx) (Ne.symm ha)] using heq (Equiv.swap i a)
  have hz : (Fintype.card ι : k) • x j = 0 := by
    simpa only [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k] using hs
  have hj : x j = 0 := (smul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact funext fun a ↦ (hconst a).trans hj

namespace Submodule

variable {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [Fintype ι] [Nonempty ι]

/-- The mixed trace with a nonconstant coefficient row kills the entire symmetric space.
No choice of a nonzero Lie vector or transport of that vector between pairs is required. -/
theorem eq_bot_of_symmetric_mixed_trace (C : Submodule k (ι → V))
    (hsym : ∀ σ : Equiv.Perm ι, ∀ x ∈ C, (fun i ↦ x (σ i)) ∈ C)
    (hsum : ∀ x ∈ C, ∑ i, x i = 0) (l : ι → k)
    (hmixed : ∀ x ∈ C, ∑ i, l i • x i = 0)
    (hne : ∃ i j, l i ≠ l j) : C = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦
    Fintype.eq_zero_of_permuted_sum l x hne (hsum x hx) fun π ↦ hmixed _ (hsym π x hx)

end Submodule

namespace LinearMap

variable {k T X Y : Type*} [Field k]
  [AddCommGroup T] [Module k T] [FiniteDimensional k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The paired map adds no rank once its two ordered kernels agree. -/
theorem finrank_range_prod_of_ker_eq (x : T →ₗ[k] X) (y : T →ₗ[k] Y)
    (h : ker x = ker y) :
    Module.finrank k (range (x.prod y)) = Module.finrank k (range x) ∧
      Module.finrank k (range x) = Module.finrank k (range y) := by
  have hp := (x.prod y).finrank_range_add_finrank_ker
  have hx := x.finrank_range_add_finrank_ker
  have hy := y.finrank_range_add_finrank_ker
  rw [ker_prod, ← h, inf_idem] at hp
  rw [← h] at hy
  constructor <;> lia

end LinearMap
