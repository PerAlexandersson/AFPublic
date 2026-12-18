/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ByContra

/-!
# Sums of symmetric families of kernels

As long as one subspace is missing from a sum, symmetry forces each new
label to increase dimension. We count these increases in a finite-dimensional
subspace, even when the ambient space is infinite-dimensional.
-/

public section

namespace Submodule

open Module

variable {K ι T : Type} [Field K] [AddCommGroup T] [Module K T]

/-- Sum of the submodules indexed by a finite label set. -/
@[expose] def labelSum (A : ι → Submodule K T) (S : Finset ι) : Submodule K T :=
  ⨆ i : S, A i.val

/-- Starting with the labels in `P`, at most the codimension of their sum in `V`
more labels are needed. Symmetry allows any set of the resulting size. -/
theorem labelSum_eq_of_codim (V : Submodule K T) [FiniteDimensional K V]
    (A : ι → Submodule K T) (hle : ∀ i, A i ≤ V)
    (hsym : ∀ S U : Finset ι, S.card = U.card →
      finrank K (labelSum A S) = finrank K (labelSum A U))
    (P S : Finset ι) (hS : finrank K V + P.card ≤ finrank K (labelSum A P) + S.card) :
    labelSum A S = ⨆ i, A i := by
  classical
  have sub (U : Finset ι) : labelSum A U ≤ V := iSup_le fun i ↦ hle i.val
  have finite (U) : FiniteDimensional K (labelSum A U) := finiteDimensional_of_le (sub U)
  have mono : Monotone (labelSum A) := fun U R h ↦
    iSup_le fun i ↦ le_iSup (fun j : R ↦ A j.val) ⟨i.val, h i.property⟩
  refine le_antisymm (iSup_le fun i ↦ le_iSup A i.val) (iSup_le fun j ↦ ?_)
  by_contra hj
  -- Adding j strictly increases the dimension of every partial sum inside S.
  have grow (U : Finset ι) (hu : U ⊆ S) :
      finrank K (labelSum A U) < finrank K (labelSum A (insert j U)) := by
    refine finrank_lt_finrank_of_lt (lt_of_le_not_ge (mono (Finset.subset_insert _ _)) ?_)
    exact fun h ↦ hj ((le_iSup (fun i : ↥(insert j U) ↦ A i.val)
      ⟨j, Finset.mem_insert_self _ _⟩).trans (h.trans (mono hu)))
  have count (U : Finset ι) (hu : U ⊆ S) (hp : P.card ≤ U.card) :
      finrank K (labelSum A P) + U.card ≤ finrank K (labelSum A U) + P.card := by
    induction U using Finset.induction_on with
    | empty =>
      obtain rfl : P = ∅ := by simpa using hp
      exact le_rfl
    | @insert i U hi ih =>
      by_cases h : P.card ≤ U.card
      · have hu' := (Finset.subset_insert i U).trans hu
        have hj' : j ∉ U := fun hmem ↦ hj
          ((le_iSup (fun l : S ↦ A l.val) ⟨j, hu' hmem⟩))
        have := ih hu' h
        have := grow U hu'
        rw [hsym (insert i U) (insert j U) (by simp [hi, hj']), Finset.card_insert_of_notMem hi]
        lia
      · have he : P.card = (insert i U).card := by
          rw [Finset.card_insert_of_notMem hi] at hp ⊢
          lia
        rw [hsym _ _ he, he]
  have := finrank_mono (sub P)
  have := count S (Finset.Subset.refl S) (by lia)
  have := grow S (Finset.Subset.refl S)
  have := finrank_mono (sub (insert j S))
  lia

/-- Two kernels already span a subspace of codimension `s - a` in `V`. -/
theorem labelSum_eq_of_pair_ranks (V : Submodule K T) [FiniteDimensional K V]
    (A : ι → Submodule K T) (hle : ∀ i, A i ≤ V)
    (s a : ℕ) (hsingle : ∀ i, finrank K (A i) + s = finrank K V)
    (hpair : ∀ i j, i ≠ j →
      finrank K (A i ⊓ A j : Submodule K T) + s + a = finrank K V)
    (hsym : ∀ S U : Finset ι, S.card = U.card →
      finrank K (labelSum A S) = finrank K (labelSum A U))
    (S : Finset ι) (hS : s - a + 2 ≤ S.card) : labelSum A S = ⨆ i, A i := by
  classical
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by lia)
  apply labelSum_eq_of_codim V A hle hsym {i, j} S
  have hsup : A i ⊔ A j ≤ labelSum A {i, j} :=
    sup_le (le_iSup (fun l : ({i, j} : Finset ι) ↦ A l.val) ⟨i, by simp⟩)
      (le_iSup (fun l : ({i, j} : Finset ι) ↦ A l.val) ⟨j, by simp⟩)
  have hfd (l) : FiniteDimensional K (A l) := finiteDimensional_of_le (hle l)
  have : FiniteDimensional K (labelSum A {i, j}) :=
    finiteDimensional_of_le (show labelSum A {i, j} ≤ V from iSup_le fun l ↦ hle l.val)
  have := finrank_mono hsup
  have := finrank_sup_add_finrank_inf_eq (A i) (A j)
  have := hsingle i
  have := hsingle j
  have := hpair i j hij
  rw [Finset.card_pair hij]
  lia

/-- When the joint codimension increases from `s` to `s + a` on pairs and
`s < 2 * a`, any `a + 1` labels suffice for the full sum. -/
theorem labelSum_eq_of_increment [FiniteDimensional K T] (A : ι → Submodule K T)
    (s a : ℕ) (hs : s < 2 * a)
    (hsingle : ∀ i, Module.finrank K (A i) + s = Module.finrank K T)
    (hpair : ∀ i j, i ≠ j →
      Module.finrank K (A i ⊓ A j : Submodule K T) + s + a = Module.finrank K T)
    (hsym : ∀ S U : Finset ι, S.card = U.card →
      Module.finrank K (labelSum A S) = Module.finrank K (labelSum A U))
    (S : Finset ι) (hS : a + 1 ≤ S.card) : labelSum A S = ⨆ i, A i := by
  refine labelSum_eq_of_pair_ranks (⊤ : Submodule K T) A (fun _ ↦ le_top) s a
    (by simpa only [finrank_top] using hsingle) (by simpa only [finrank_top] using hpair)
    hsym S (by lia)

end Submodule
