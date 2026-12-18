/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Push

/-!
# Independent coordinates from a height bound

Evaluating the coordinates outside a maximal independent subfamily one at a time
gives a strict chain of prime kernels.
-/

public section

namespace MvPolynomial

private noncomputable def partialValues {k σ : Type} [Field k] [DecidableEq σ]
    (x : σ → k) (s : Finset σ) (i : σ) : MvPolynomial σ k :=
  if i ∈ s then C (x i) else X i

private theorem partialValues_independent {K k σ : Type} [Field K] [Field k] [Algebra K k]
    [DecidableEq σ] {x : σ → k} {s S : Finset σ} {i : σ}
    (hs : AlgebraicIndependent K (fun j : s ↦ x j)) (hS : s ⊆ S) (hi : i ∉ S) :
    AlgebraicIndependent K (fun j : (insert i s : Finset σ) ↦ partialValues x S j) := by
  have his : i ∉ s := fun h ↦ hi (hS h)
  let e : (insert i s : Finset σ) ≃ PUnit.{1} ⊕ s :=
    (Finset.subtypeInsertEquivOption his).trans
      ((Equiv.optionEquivSumPUnit s).trans (Equiv.sumComm s PUnit))
  have hX : AlgebraicIndependent k (fun _ : PUnit ↦ (X i : MvPolynomial σ k)) :=
    (algebraicIndependent_X σ k).comp (fun _ : PUnit ↦ i)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply (algebraicIndependent_equiv e.symm).mp
  have he : (fun j : (insert i s : Finset σ) ↦ partialValues x S j) ∘ e.symm =
      Sum.elim (fun _ : PUnit ↦ X i) (algebraMap k _ ∘ fun j : s ↦ x j) := by
    funext j
    rcases j with j | j
    · change partialValues x S i = X i
      exact ite_eq_right hi
    · change partialValues x S j = C (x j)
      exact ite_eq_left (hS j.2)
  rw [he]
  exact hs.sumElim_comp hX

/-- A bound on the height of the evaluation kernel bounds the number of coordinates
outside an algebraically independent subfamily. -/
theorem exists_independent_of_height_le {K k σ : Type} [Field K] [Field k] [Algebra K k]
    [Fintype σ] {x : σ → k} {n : ℕ}
    (h : (RingHom.ker (aeval (R := K) x).toRingHom).height ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → σ),
      AlgebraicIndependent K (x ∘ d) ∧ Fintype.card σ ≤ Fintype.card ι + n := by
  classical
  let good := (Finset.univ : Finset (Finset σ)).filter
    (fun (s : Finset σ) ↦ AlgebraicIndependent K (fun j : s ↦ x j))
  have hempty : ∅ ∈ good := by
    let : IsEmpty (↑(∅ : Finset σ) : Type) := Finset.isEmpty_coe_sort.mpr rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  obtain ⟨s, hs⟩ := good.exists_maximal ⟨∅, hempty⟩
  have hsI : AlgebraicIndependent K (fun j : s ↦ x j) := (Finset.mem_filter.mp hs.1).2
  have hdep {i : σ} (hi : i ∉ s) :
      ¬ AlgebraicIndependent K (fun j : (insert i s : Finset σ) ↦ x j) := by
    intro hind
    have hmem : insert i s ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
    exact hi (hs.2 hmem (Finset.subset_insert i s) (Finset.mem_insert_self i s))
  let w := partialValues x
  let P (S : Finset σ) := RingHom.ker (aeval (R := K) (w S)).toRingHom
  have hmono {S T : Finset σ} (hST : S ⊆ T) : P S ≤ P T := by
    let E := (aeval (R := k) (w T)).restrictScalars K
    have hcomp : E.comp (aeval (R := K) (w S)) = aeval (R := K) (w T) := by
      refine algHom_ext fun j ↦ ?_
      by_cases hj : j ∈ S
      · simp [E, w, partialValues, hj, hST hj]
      · simp [E, w, partialValues, hj]
    intro p hp
    change aeval (R := K) (w S) p = 0 at hp
    change aeval (R := K) (w T) p = 0
    rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
  have hstep {S : Finset σ} {i : σ} (hS : s ⊆ S) (hi : i ∉ S) :
      P S < P (insert i S) := by
    have hrel := hdep (fun h ↦ hi (hS h))
    rw [algebraicIndependent_iff] at hrel
    push Not at hrel
    obtain ⟨p, hp, hp₀⟩ := hrel
    let d : ↥(insert i s) → σ := Subtype.val
    have hval : w (insert i S) ∘ d = fun j : (insert i s : Finset σ) ↦ C (x j) := by
      funext j
      exact ite_eq_left (Finset.insert_subset_insert i hS j.2)
    have hp' : rename d p ∈ P (insert i S) := by
      change aeval (R := K) (w (insert i S)) (rename d p) = 0
      rw [aeval_rename, hval]
      have he : aeval (R := K) (fun j : (insert i s : Finset σ) ↦ C (σ := σ) (x j)) p =
          C (aeval (R := K) (fun j : (insert i s : Finset σ) ↦ x j) p) :=
        (comp_aeval_apply _ ((Algebra.ofId k (MvPolynomial σ k)).restrictScalars K) _).symm
      rw [he, hp, map_zero]
    refine lt_of_le_not_ge (hmono (Finset.subset_insert i S)) fun hle ↦ ?_
    have hz := hle hp'
    change aeval (R := K) (w S) (rename d p) = 0 at hz
    rw [aeval_rename] at hz
    exact hp₀ ((partialValues_independent hsI hS hi).eq_zero_of_aeval_eq_zero p hz)
  have hheight (t : Finset σ) (ht : ∀ i ∈ t, i ∉ s) :
      (t.card : ℕ∞) ≤ (P (s ∪ t)).height := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have his := ht i (Finset.mem_insert_self i t)
      have hiS : i ∉ s ∪ t := by simp [his, hi]
      have : (P (s ∪ t)).IsPrime := RingHom.ker_isPrime _
      have : (P (insert i (s ∪ t))).IsPrime := RingHom.ker_isPrime _
      have hinc := Ideal.height_add_one_le_of_lt_of_isPrime
        (hstep Finset.subset_union_left hiS)
      rw [Finset.card_insert_of_notMem hi, Finset.union_insert, ENat.natCast_add, Nat.cast_one]
      exact (add_le_add_left (ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))) 1).trans hinc
  have huniv : P Finset.univ = RingHom.ker (aeval (R := K) x).toRingHom := by
    have he : (aeval (R := K) (w Finset.univ)).toRingHom =
        C.comp (aeval (R := K) x).toRingHom := by
      apply ringHom_ext
      · simp
      · simp [w, partialValues]
    change RingHom.ker (aeval (R := K) (w Finset.univ)).toRingHom = _
    rw [he]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, C_eq_zero]
  have hbound := hheight sᶜ (fun i hi ↦ Finset.mem_compl.mp hi)
  rw [Finset.union_compl, huniv] at hbound
  refine ⟨s, inferInstance, Subtype.val, hsI, ?_⟩
  rw [Fintype.card_coe, ← Finset.card_add_card_compl s]
  exact Nat.add_le_add_left (ENat.natCast_le_natCast.mp (hbound.trans h)) _

end MvPolynomial
