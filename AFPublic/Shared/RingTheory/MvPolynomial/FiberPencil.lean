/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.FiberDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Push

/-!
# A degree bound for a pencil along a fiber

If the polynomial weights span a pencil, a first derivative of the pencil
coefficients already yields the degree bound.
-/

public section

namespace MvPolynomial

variable {F σ k : Type} [Field F] [Field k] [Algebra k F] {n : ℕ}

local notation "P" => MvPolynomial σ F
local notation "L" => FractionRing P
local notation "ι" => algebraMap P L

/-- In a primitive rank-two polynomial relation along a fiber, the weights
have total degree at most one. -/
theorem FiberIndependent.totalDegree_le_one {x : Fin (n + 1) → F} {w : Fin (n + 1) → P}
    (hi : FiberIndependent k x w) (hg : ∀ f, (∀ i, f ∣ w i) → IsUnit f)
    (he : ∑ i, C (x i) * w i = 0) {j : Fin (n + 1)} (hl : LinearIndependent F ![w 0, w j])
    (hs : ∀ i, ∃ p q : F, w i = C p * w 0 + C q * w j) :
    ∀ i, (w i).totalDegree ≤ 1 := by
  classical
  choose p q hpq using hs
  have hrel : IsRelPrime (w 0) (w j) := by
    intro f h0 hj
    apply hg f
    intro i
    rw [hpq i]
    exact (dvd_mul_of_dvd_right h0 _).add (dvd_mul_of_dvd_right hj _)
  have hlin {u v : F} (h : C u * w 0 + C v * w j = 0) : u = 0 ∧ v = 0 := by
    have hsum : ∑ i : Fin 2, ![u, v] i • ![w 0, w j] i = 0 := by
      rw [Fin.sum_univ_two]
      change u • w 0 + v • w j = 0
      simpa only [smul_eq_C_mul] using h
    have hz := Fintype.linearIndependent_iff.mp hl _ hsum
    exact ⟨hz 0, hz 1⟩
  have hq0 : q 0 = 0 := by
    refine (hlin (u := p 0 - 1) (v := q 0) ?_).2
    rw [map_sub, sub_mul, map_one, one_mul, sub_add_eq_add_sub, ← hpq 0, sub_self]
  have hqj : q j = 1 := by
    apply sub_eq_zero.mp
    refine (hlin (u := p j) (v := q j - 1) ?_).2
    rw [map_sub, sub_mul, map_one, one_mul, ← add_sub_assoc, ← hpq j, sub_self]
  obtain ⟨δ, D, hc, _, hfix, hli⟩ := hi
  have hnonconst : ∃ t i, D t (ι (C (q i))) ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : C (∑ i, x i * p i) * w 0 + C (∑ i, x i * q i) * w j = 0 := by
      rw [← he]
      simp only [map_sum, Finset.sum_mul, map_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpq i, mul_add, mul_assoc, mul_assoc]
    have hq := (hlin hsum).2
    rw [Fin.sum_univ_succ, hq0, mul_zero, zero_add] at hq
    have hq' := congrArg ((ι).comp C) hq
    simp only [RingHom.comp_apply, map_sum, map_mul, map_zero] at hq'
    have hz := hli (fun i ↦ ι (C (q i.succ))) (fun t i ↦ h t i.succ) hq'
    have hall (i : Fin (n + 1)) : q i = 0 := by
      refine Fin.cases hq0 (fun i ↦ ?_) i
      apply C_injective σ F
      apply IsFractionRing.injective P L
      simpa only [map_zero] using hz i
    exact one_ne_zero (hqj.symm.trans (hall j))
  obtain ⟨t, i, ht⟩ := hnonconst
  obtain ⟨u, hu, hu'⟩ := hc t (p i)
  obtain ⟨v, hv, hv'⟩ := hc t (q i)
  have hv₀ : v ≠ 0 := fun h ↦ ht (by rw [hv', h, map_zero])
  have hderiv : w 0 * u + w j * v = 0 := by
    apply IsFractionRing.injective P L
    have h := congrArg (fun f : P ↦ D t (ι f)) (hpq i)
    simpa only [hfix, map_add, map_mul, Derivation.leibniz, smul_eq_mul, mul_zero,
      zero_add, hu', hv', map_zero] using h.symm
  have hnj : w j ≠ 0 := hl.ne_zero (1 : Fin 2)
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at hderiv
    exact mul_ne_zero hnj hv₀ hderiv
  have hdvd₀ : w 0 ∣ v := by
    apply hrel.dvd_of_dvd_mul_left
    apply (dvd_add_right (dvd_mul_right (w 0) u)).mp
    rw [hderiv]
    exact dvd_zero _
  have hdvdj : w j ∣ u := by
    apply hrel.symm.dvd_of_dvd_mul_left
    apply (dvd_add_left (dvd_mul_right (w j) v)).mp
    rw [hderiv]
    exact dvd_zero _
  have hd₀ := (totalDegree_le_of_dvd_of_isDomain hdvd₀ hv₀).trans hv
  have hdj := (totalDegree_le_of_dvd_of_isDomain hdvdj hu₀).trans hu
  intro i
  rw [hpq i]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hd₀)
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hdj)

end MvPolynomial
