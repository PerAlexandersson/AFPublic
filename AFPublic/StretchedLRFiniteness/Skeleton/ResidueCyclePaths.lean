/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic
public import AFPublic.Shared.RingTheory.MvPolynomial.CycleInvariant
public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Cycle

/-! # Simple cycles through a selected extension arrow -/

public section

noncomputable section

namespace Relation

variable {α : Type*} {r : α → α → Prop} {a b : α}

/-- Erase loops in a directed path while retaining both endpoints. -/
theorem ReflTransGen.exists_nodup_chain (h : ReflTransGen r a b) :
    ∃ l : List α, (a :: l).Nodup ∧ (a :: l).IsChain r ∧
      (a :: l).getLast (by simp) = b := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, .singleton _, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hnodup, hchain, hlast⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨xs, ys, heq, _⟩ := List.eq_append_cons_of_mem ha
      rw [heq] at hnodup hchain
      simp only [heq, List.getLast_append_of_right_ne_nil xs (a :: ys) (by simp)] at hlast
      exact ⟨ys, hnodup.of_append_right, hchain.right_of_append,
        by simpa using hlast⟩
    · exact ⟨c :: l, List.nodup_cons.mpr ⟨ha, hnodup⟩,
        .cons_cons hac hchain, by simpa using hlast⟩

/-- Rotation of a nonempty finite interval visits every index. -/
theorem finRotate_isCycleSuccessor (n : ℕ) :
    MvPolynomial.IsCycleSuccessor (finRotate n) := by
  intro i j
  let : NeZero n := ⟨by have := i.isLt; lia⟩
  refine ⟨(j - i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate]
  simp [finCycle, add_sub_cancel]

/-- A selected non-loop edge and any return path contain a simple directed cycle
through that edge. The finite interval starts at `b` and ends at `a`. -/
theorem exists_simple_cycle_through_edge (hne : a ≠ b) (hab : r a b)
    (hreturn : ReflTransGen r b a) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ v : Fin n → α,
      Function.Injective v ∧ (∀ i, r (v i) (v (finRotate n i))) ∧
      ∃ i, v i = a ∧ v (finRotate n i) = b ∧ i.val + 1 = n := by
  classical
  obtain ⟨l, hnodup, hchain, hlast⟩ := hreturn.exists_nodup_chain
  have hn : 2 ≤ (b :: l).length := by
    cases l with
    | nil => simp only [List.getLast_singleton] at hlast; exact (hne hlast.symm).elim
    | cons c l => simp
  have hlast' : (b :: l).get (Fin.last l.length) = a := by
    simpa [List.get_eq_getElem, List.getLast_eq_getElem] using hlast
  refine ⟨(b :: l).length, hn, (b :: l).get, List.nodup_iff_injective_get.mp hnodup,
    ?_, ?_⟩
  · intro i
    by_cases hi : i.val < l.length
    · change r ((b :: l).get i) ((b :: l).get (finRotate (l.length + 1) i))
      rw [show finRotate (l.length + 1) i = ⟨i.val + 1, by simpa using hi⟩ from
        finRotate_of_lt hi]
      exact List.isChain_iff_getElem.mp hchain i.val (by simpa using hi)
    · have heq : i = Fin.last l.length := Fin.ext (by have := i.isLt; simp at *; lia)
      subst i
      change r ((b :: l).get (Fin.last l.length))
        ((b :: l).get (finRotate (l.length + 1) (Fin.last l.length)))
      rw [finRotate_last, hlast']
      exact hab
  · exact ⟨Fin.last l.length, hlast', by simp, by simp⟩

end Relation
