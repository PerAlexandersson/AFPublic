/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Push

/-!
# Consecutive rank drops in a symmetric family

If the total rank drop is at least twice the first drop, some pair of
successive drops has its second drop strictly greater than half the first.
-/

public section

namespace Finset

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Freeze labels until the next rank drop is more than half the current drop. -/
theorem exists_rank_step (r : Finset J → ℕ) (hm : Antitone r)
    (hsym : ∀ S U : Finset J, S.card = U.card → r S = r U)
    (t : ℕ) (ht : ∀ j, r {j} + t = r ∅)
    (hd : r univ + 2 * t ≤ r ∅) (hp : r univ < r ∅) :
    ∃ (S : Finset J) (s a : ℕ), 2 ≤ Sᶜ.card ∧ s < 2 * a ∧
      (∀ i ∉ S, r (insert i S) + s = r S) ∧
      (∀ i ∉ S, ∀ j ∉ S, i ≠ j → r (insert i (insert j S)) + s + a = r S) := by
  -- Keep as many labels as possible while the next drop uses at most half the rank left.
  let good (S : Finset J) := r univ < r S ∧ ∀ i ∉ S, r S + r univ ≤ 2 * r (insert i S)
  have he : good ∅ := by
    refine ⟨hp, fun i _ ↦ ?_⟩
    rw [insert_empty_eq]
    have := ht i
    lia
  let options := univ.powerset.filter good
  have mem (S) : S ∈ options ↔ good S := by simp [options]
  obtain ⟨S, hS, hmax⟩ := options.exists_max_image card ⟨∅, (mem _).mpr he⟩
  obtain ⟨hpos, hhalf⟩ := (mem S).mp hS
  have hne : S ≠ univ := fun h ↦ (ne_of_lt hpos) (congrArg r h.symm)
  obtain ⟨i, hi⟩ := not_forall.mp (mt eq_univ_of_forall hne)
  have hfirst := hhalf i hi
  have hnext : ¬good (insert i S) := by
    intro h
    exact (card_lt_card (ssubset_insert hi)).not_ge (hmax _ ((mem _).mpr h))
  have hlarge := mt (And.intro (show r univ < r (insert i S) by lia)) hnext
  push Not at hlarge
  obtain ⟨j, hj, hsecond⟩ := hlarge
  obtain ⟨hji, hjS⟩ := not_or.mp (mt mem_insert.mpr hj)
  have htwo : 1 < Sᶜ.card :=
    one_lt_card.mpr ⟨j, mem_compl.mpr hjS, i, mem_compl.mpr hi, hji⟩
  have := hm (subset_insert i S)
  have := hm (subset_insert j (insert i S))
  refine ⟨S, r S - r (insert i S), r (insert i S) - r (insert j (insert i S)),
    htwo, by lia, fun k hk ↦ ?_, fun k hk l hl hkl ↦ ?_⟩
  · rw [hsym _ (insert i S) (by simp [hk, hi])]
    lia
  · rw [hsym _ (insert j (insert i S)) (by simp [hk, hl, hkl, hj, hi])]
    lia

end Finset
