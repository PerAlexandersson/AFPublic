/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# Bases selected by an ordered scan

Keep a vector exactly when it is outside the span of every earlier vector.
The preceding span includes dependent vectors as well as retained vectors.
The resulting basis consists of the specified vectors, also in a quotient.
-/

@[expose] public noncomputable section

namespace Module

open Finset Submodule

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [LinearOrder ι]

/-- The span of all vectors preceding an index. -/
def previousSpan (v : ι → V) (i : ι) : Submodule k V :=
  Submodule.span k (v '' Set.Iio i)

/-- Indices retained by the ordered linear scan. -/
abbrev GreedyIndex (v : ι → V) := {i : ι // v i ∉ previousSpan (k := k) v i}

/-- The retained vectors are linearly independent; finite relations have a last term. -/
theorem linearIndependent_greedy (v : ι → V) :
    LinearIndependent k (fun i : GreedyIndex (k := k) v => v i.1) := by
  classical
  apply linearIndependent_iff.mpr
  intro l hl
  by_contra hne
  have hs := Finsupp.support_nonempty_iff.mpr hne
  let i := l.support.max' hs
  have hi : i ∈ l.support := Finset.max'_mem _ _
  have hsum : ∑ t ∈ l.support.erase i, l t • v t.1 ∈ previousSpan (k := k) v i.1 := by
    apply Submodule.sum_mem
    intro t ht
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨t.1, ?_, rfl⟩
    have hti : t < i := lt_of_le_of_ne
      (Finset.le_max' l.support t (Finset.mem_erase.mp ht).2)
      (Finset.mem_erase.mp ht).1
    exact hti
  have he : l i • v i.1 = -(∑ t ∈ l.support.erase i, l t • v t.1) := by
    rw [eq_neg_iff_add_eq_zero]
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_erase_add _ _ hi] at hl
    simpa [add_comm] using hl
  exact i.2 ((Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hi)).mp
    (he ▸ (Submodule.neg_mem _ hsum)))

variable {N : ℕ}

/-- Earlier dependent vectors do not change the final retained span. -/
theorem span_greedy_eq_span (v : Fin N → V) :
    Submodule.span k (Set.range (fun i : GreedyIndex (k := k) v => v i.1)) =
      Submodule.span k (Set.range v) := by
  classical
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have aux (n : ℕ) : ∀ i : Fin N, i.val < n → v i ∈
        Submodule.span k (Set.range (fun t : GreedyIndex (k := k) v => v t.1)) := by
      induction n with
      | zero => intro i hi; lia
      | succ n ih =>
        intro i hi
        by_cases hin : i.val < n
        · exact ih i hin
        by_cases hm : v i ∈ previousSpan (k := k) v i
        · apply (Submodule.span_le.mpr ?_) hm
          rintro _ ⟨t, ht, rfl⟩
          exact ih t (by have := ht; change t.val < i.val at this; lia)
        · exact Submodule.subset_span ⟨⟨i, hm⟩, rfl⟩
    exact aux N i i.2

/-- A spanning ordered family gives an actual basis consisting of its retained vectors. -/
def greedyBasis (v : Fin N → V) (hv : Submodule.span k (Set.range v) = ⊤) :
    Module.Basis (GreedyIndex (k := k) v) k V :=
  Module.Basis.mk (linearIndependent_greedy v) (by rw [span_greedy_eq_span, hv])

@[simp] theorem greedyBasis_apply (v : Fin N → V)
    (hv : Submodule.span k (Set.range v) = ⊤) (i : GreedyIndex (k := k) v) :
    greedyBasis v hv i = v i.1 := by
  simp [greedyBasis]

/-- Scan specified basis vectors after passing to an actual submodule quotient. -/
def quotientGreedyBasis (b : Module.Basis (Fin N) k V) (W : Submodule k V) :
    Module.Basis (GreedyIndex (k := k) (fun i => W.mkQ (b i))) k (V ⧸ W) := by
  apply greedyBasis
  change Submodule.span k (Set.range (W.mkQ ∘ b)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    LinearMap.range_eq_top]
  exact Submodule.mkQ_surjective W

end Module
