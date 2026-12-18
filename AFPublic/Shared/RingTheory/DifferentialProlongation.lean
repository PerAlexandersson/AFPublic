/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic
public import AFPublic.Shared.RingTheory.TraceModuleOrder

/-! # Commuting multi-index prolongations -/

@[expose] public section

noncomputable section

namespace DifferentialModule

variable {K ι J : Type*} [Field K]

/-- The derivative multi-index of a connection word. -/
def wordIndex (w : List ι) : ι →₀ ℕ := (w.map (fun i ↦ Finsupp.single i 1)).sum

@[simp] theorem wordIndex_nil : wordIndex ([] : List ι) = 0 := rfl

@[simp] theorem wordIndex_cons (i : ι) (w : List ι) :
    wordIndex (i :: w) = Finsupp.single i 1 + wordIndex w := rfl

@[simp] theorem wordIndex_append (w v : List ι) : wordIndex (w ++ v) = wordIndex w + wordIndex v :=
  by simp [wordIndex]

theorem wordIndex_eq_toFinsupp [DecidableEq ι] (w : List ι) :
    wordIndex w = (w : Multiset ι).toFinsupp := by
  classical
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordIndex_cons, ih]
    change Finsupp.single i 1 + (w : Multiset ι).toFinsupp =
      Multiset.toFinsupp (({i} : Multiset ι) + (w : Multiset ι))
    rw [map_add, Multiset.toFinsupp_singleton]

/-- The total derivative exponent is the word length. -/
@[simp] theorem degree_wordIndex (w : List ι) : (wordIndex w).degree = w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, add_comm]

/-- Concatenating connection words composes their additive prolongations. -/
theorem prolong_append (δ : ι → Derivation ℤ K K) (w v : List ι) :
    (prolong δ (w ++ v) : Free K ι J →+ _) = (prolong δ w).comp (prolong δ v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.cons_append, prolong, ih, AddMonoidHom.comp_assoc]

/-- Commuting coefficient derivations make prolongations invariant under word permutation. -/
theorem prolong_perm (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) {w v : List ι} (h : w.Perm v) :
    (prolong δ w : Free K ι J →+ _) = prolong δ v := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [prolong, ih]
  | swap i j w => exact AddMonoidHom.ext fun f ↦ connection_commute δ hδ j i (prolong δ w f)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two words with the same multi-index have exactly the same connection action. -/
theorem prolong_eq_of_wordIndex_eq (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) {w v : List ι}
    (h : wordIndex w = wordIndex v) : (prolong δ w : Free K ι J →+ _) = prolong δ v := by
  classical
  refine prolong_perm δ hδ (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective ?_))
  simpa only [wordIndex_eq_toFinsupp] using h

/-- Every multi-index is the index of a word listing its multiset of directions. -/
theorem wordIndex_surjective : Function.Surjective (wordIndex (ι := ι)) := by
  classical
  intro a
  exact ⟨a.toMultiset.toList, by rw [wordIndex_eq_toFinsupp, Multiset.coe_toList,
    Finsupp.toMultiset_toFinsupp]⟩

/-- Choose one finite connection word for each formal derivative multi-index. -/
def derivativeWord (a : ι →₀ ℕ) : List ι := (wordIndex_surjective a).choose

@[simp] theorem wordIndex_derivativeWord (a : ι →₀ ℕ) : wordIndex (derivativeWord a) = a :=
  (wordIndex_surjective a).choose_spec

@[simp] theorem length_derivativeWord (a : ι →₀ ℕ) : (derivativeWord a).length = a.degree := by
  rw [← degree_wordIndex, wordIndex_derivativeWord]

/-- Actual multi-index prolongation; only the choice of its representing word is arbitrary. -/
def multiProlong (δ : ι → Derivation ℤ K K) (a : ι →₀ ℕ) : Free K ι J →+ Free K ι J :=
  prolong δ (derivativeWord a)

/-- Any word realizes its multi-index prolongation. -/
theorem prolong_eq_multiProlong (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (w : List ι) :
    (prolong δ w : Free K ι J →+ _) = multiProlong δ (wordIndex w) :=
  prolong_eq_of_wordIndex_eq δ hδ (wordIndex_derivativeWord _).symm

@[simp] theorem multiProlong_zero (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) :
    (multiProlong δ 0 : Free K ι J →+ _) = AddMonoidHom.id _ := by
  exact (prolong_eq_of_wordIndex_eq δ hδ (w := [])
    (wordIndex_derivativeWord 0).symm).symm

/-- Addition of multi-indices composes actual prolongations. -/
theorem multiProlong_add (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (a b : ι →₀ ℕ) :
    (multiProlong δ (a + b) : Free K ι J →+ _) =
      (multiProlong δ a).comp (multiProlong δ b) := by
  change prolong δ (derivativeWord (a + b)) =
    (prolong δ (derivativeWord a)).comp (prolong δ (derivativeWord b))
  rw [← prolong_append]
  exact prolong_eq_of_wordIndex_eq δ hδ (by simp)

/-- A one-letter multi-index acts by the given connection, including coefficient derivation. -/
theorem multiProlong_single (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (i : ι) :
    (multiProlong δ (Finsupp.single i 1) : Free K ι J →+ _) = connection δ i := by
  have h := prolong_eq_of_wordIndex_eq (J := J) δ hδ (w := derivativeWord (Finsupp.single i 1))
    (v := [i]) (by simp)
  simpa only [multiProlong, prolong, AddMonoidHom.comp_id] using h

/-- Multi-index prolongation has the expected actual total-order bound. -/
theorem multiProlong_mem_orderAtMost (δ : ι → Derivation ℤ K K) (a : ι →₀ ℕ)
    (d : ℕ) (f : Free K ι J) (hf : f ∈ orderAtMost d) :
    multiProlong δ a f ∈ orderAtMost (d + a.degree) := by
  simpa only [multiProlong, length_derivativeWord] using
    prolong_mem_orderAtMost δ (derivativeWord a) d f hf

end DifferentialModule
