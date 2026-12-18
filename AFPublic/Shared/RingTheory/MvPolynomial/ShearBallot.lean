/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import AFPublic.Shared.RingTheory.MvPolynomial.LeadingBallot
import Mathlib.Tactic

/-! # Shear invariance forces ballot inequalities -/

public section

noncomputable section

namespace MvPolynomial

variable {K I σ : Type} [Field K] [Fintype I] [Fintype σ]

/-- Simultaneous shear in the variable pairs indexed by `u` and `v`. -/
@[expose] def ShearInvariant (P : MvPolynomial σ K) (u v : I → σ) : Prop :=
  ∀ (z w : σ → K) (t : K), (∀ i, w (v i) = z (v i) + t * z (u i)) →
    (∀ j, j ∉ Set.range v → w j = z j) → eval w P = eval z P

private def collapse (u v : I → σ) (a : σ →₀ ℕ) : σ →₀ ℕ :=
  ∑ j, Finsupp.single (Function.extend v u id j) (a j)

private def grouped (P : MvPolynomial σ K) (u v : I → σ) (y : I → K) :
    MvPolynomial σ K :=
  ∑ a ∈ P.support, monomial (collapse u v a) ((∏ i, y i ^ a (v i)) * P.coeff a)

variable {u v : I → σ} {P : MvPolynomial σ K}

private theorem eval_grouped (hv : Function.Injective v) (y : I → K) (z : σ → K) :
    eval z (grouped P u v y) =
      eval (fun j => z (Function.extend v u id j) * Function.extend v y 1 j) P := by
  classical
  unfold grouped
  rw [map_sum, eval_eq']
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he : ∏ j, Function.extend v y 1 j ^ a j = ∏ i, y i ^ a (v i) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image v)) (by
      intro j _ hj
      rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hj)]
      simp), Finset.prod_image hv.injOn]
    simp [hv.extend_apply]
  simp only [collapse, monomial_sum_index, ← X_pow_eq_monomial, map_mul, eval_C,
    map_prod, map_pow, eval_X, mul_pow, Finset.prod_mul_distrib, he]
  ring

variable [Infinite K]

private theorem grouped_add (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j)
    (h : ShearInvariant P u v) (y : I → K) (t : K) :
    grouped P u v (fun i => t + y i) = grouped P u v y := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_grouped hv, eval_grouped hv]
  apply h _ _ t
  · intro i
    have hu : ¬∃ j, v j = u i := fun ⟨j, hj⟩ => hd i j hj.symm
    simp only [hv.extend_apply, Function.extend_apply' _ _ _ hu, id_eq, Pi.one_apply]
    ring
  intro j hj
  simp only [Function.extend_apply' _ _ _ hj]

variable [LinearOrder σ]

private theorem translation_degree (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j)
    (h : ShearInvariant P u v) (y : I → K) (a : σ →₀ ℕ) :
    (translateSum (P.support.filter fun x => collapse u v x = collapse u v a)
      Finset.univ (fun x i => x (v i)) P.coeff y).natDegree ≤ 0 := by
  suffices translateSum (P.support.filter fun x => collapse u v x = collapse u v a)
      Finset.univ (fun x i => x (v i)) P.coeff y =
      Polynomial.C ((grouped P u v y).coeff (collapse u v a)) by
    rw [this, Polynomial.natDegree_C]
  refine Polynomial.funext fun t ↦ ?_
  rw [Polynomial.eval_C, ← grouped_add hv hd h y t]
  simp only [translateSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, apply_ite, Polynomial.eval_zero, Finset.sum_filter, grouped,
    coeff_sum, coeff_monomial]

omit [Fintype I] [LinearOrder σ] in
private theorem collapse_pair (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (x : σ →₀ ℕ) (i : I) :
    collapse u v x (u i) = x (u i) + x (v i) := by
  classical
  have hn : ¬∃ j, v j = u i := fun ⟨j, hj⟩ => hd i j hj.symm
  unfold collapse
  rw [Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (u i)),
    Finset.sum_eq_single_of_mem (v i) (by simp [(hd i i).symm])]
  · simp [hv.extend_apply, Function.extend_apply' _ _ _ hn]
  intro j hj hji
  by_cases hjv : ∃ k, v k = j
  · obtain ⟨k, rfl⟩ := hjv
    rw [hv.extend_apply, Finsupp.single_eq_of_ne]
    exact fun he => hji (congrArg v (hu he.symm))
  rw [Function.extend_apply' _ _ _ hjv, Finsupp.single_eq_of_ne]
  exact (Finset.ne_of_mem_erase hj).symm

omit [Fintype I] [LinearOrder σ] in
private theorem collapse_other (hv : Function.Injective v) {j : σ}
    (hu' : j ∉ Set.range u) (hv' : j ∉ Set.range v) (x : σ →₀ ℕ) :
    collapse u v x j = x j := by
  classical
  unfold collapse
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Function.extend_apply' _ _ _ hv']
  intro k _ hkj
  by_cases h : ∃ i, v i = k
  · obtain ⟨i, rfl⟩ := h
    rw [hv.extend_apply, Finsupp.single_eq_of_ne]
    exact fun he => hu' ⟨i, he.symm⟩
  rw [Function.extend_apply' _ _ _ h, Finsupp.single_eq_of_ne]
  exact hkj.symm

variable [LinearOrder I] [CharZero K]

omit [Fintype σ] in
/-- In a shear invariant polynomial, each prefix in the second variables
uses at most as many factors in the leading term as the strictly shorter
prefix in the first variables. The first variables must occur in increasing
order, before their respective partners. -/
theorem ShearInvariant.ballot [Finite σ] (h : ShearInvariant P u v) (hne : P ≠ 0)
    (hu : StrictMono u) (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j)
    (hlt : ∀ i, u i < v i) (k : I) :
    let a := MonomialOrder.lex.degree P
    a (v k) + ∑ i : I with i < k, a (v i) ≤ ∑ i : I with i < k, a (u i) := by
  intro a
  let := Fintype.ofFinite σ
  let s := P.support.filter fun x => collapse u v x = collapse u v a
  have ha : a ∈ P.support := MonomialOrder.lex.degree_mem_support hne
  have has : a ∈ s := Finset.mem_filter.mpr ⟨ha, rfl⟩
  have hpair (x : σ →₀ ℕ) (hx : x ∈ s) (i : I) :
      x (u i) + x (v i) = a (u i) + a (v i) := by
    rw [← collapse_pair hu.injective hv hd, ← collapse_pair hu.injective hv hd,
      (Finset.mem_filter.mp hx).2]
  have hmin (x : σ →₀ ℕ) (hx : x ∈ s) (hxa : x ≠ a) :
      ∃ j ∈ (Finset.univ : Finset I), a (v j) < x (v j) ∧
        ∀ i ∈ (Finset.univ : Finset I), i < j → a (v i) = x (v i) := by
    have hl := lt_of_le_of_ne (MonomialOrder.lex.le_degree (Finset.mem_filter.mp hx).1)
      (fun he => hxa (MonomialOrder.lex.toSyn.injective he))
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff] at hl
    obtain ⟨z, he, hz⟩ := hl
    change x z < a z at hz
    have hz' : z ∈ Set.range u := by
      by_contra hn
      by_cases hzv : z ∈ Set.range v
      · obtain ⟨i, rfl⟩ := hzv
        have h1 : x (u i) = a (u i) := he _ (hlt i)
        have := hpair x hx i
        lia
      rw [← collapse_other hv hn hzv x, ← collapse_other hv hn hzv a,
        (Finset.mem_filter.mp hx).2] at hz
      exact lt_irrefl _ hz
    obtain ⟨j, rfl⟩ := hz'
    refine ⟨j, Finset.mem_univ _, ?_, ?_⟩
    · have := hpair x hx j
      lia
    intro i _ hij
    have h1 : x (u i) = a (u i) := he _ (hu hij)
    have := hpair x hx i
    lia
  have H := ballot_of_translateSum (b := fun x i => x (v i))
    (p := fun i => a (u i) + a (v i)) (c := P.coeff) has (mem_support_iff.mp ha)
    hmin (fun x hx i _ => by have := hpair x hx i; lia)
    (fun y => translation_degree hv hd h y a) k (Finset.mem_univ k)
  rw [Finset.sum_add_distrib] at H
  lia

end MvPolynomial
