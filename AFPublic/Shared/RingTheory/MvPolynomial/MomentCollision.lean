/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Collisions detected by polynomial moments -/

namespace MvPolynomial

open scoped BigOperators

/-- If the weighted polynomial moments vanish, any point with weight one has
the same coordinates as a point of weight different from one. -/
public theorem exists_collision_of_moments_eq_zero {G σ k K : Type} [Fintype G]
    [Field k] [Field K] [CharZero K] [Algebra k K] (x : G → σ → K) (w : G → K)
    (i : G) (hi : w i = 1) (hm : ∀ f : MvPolynomial σ k, ∑ j, w j * aeval (x j) f = 0) :
    ∃ j, x j = x i ∧ w j ≠ 1 := by
  classical
  let c : (MvPolynomial σ k →ₐ[k] K) →₀ K := ∑ j, Finsupp.single (aeval (x j)) (w j)
  have hc : Finsupp.linearCombination K AlgHom.toLinearMap c = 0 := by
    apply LinearMap.ext
    intro f
    simpa only [c, map_sum, Finsupp.linearCombination_single, LinearMap.sum_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply] using hm f
  have hz : c = 0 :=
    (linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap k (MvPolynomial σ k) K)) c hc
  let s : Finset G := Finset.univ.filter fun j ↦
    (aeval (R := k) (x j)) = aeval (x i)
  have hs : s.Nonempty := ⟨i, by simp [s]⟩
  have hsum : ∑ j ∈ s, w j = 0 := by
    calc
      ∑ j ∈ s, w j = c (aeval (x i)) := by
        simp only [s, c, Finset.sum_filter, Finsupp.finsetSum_apply, Finsupp.single_apply]
      _ = 0 := by rw [hz, Finsupp.zero_apply]
  by_contra hn
  have hw (j : G) (hj : j ∈ s) : w j = w i := by
    have he := (Finset.mem_filter.mp hj).2
    have hx : x j = x i := by
      funext a
      simpa only [aeval_X] using DFunLike.congr_fun he (X a)
    by_contra hw
    exact hn ⟨j, hx, fun h ↦ hw (h.trans hi.symm)⟩
  rw [Finset.sum_congr rfl hw, Finset.sum_const, hi, nsmul_one] at hsum
  exact (Nat.cast_ne_zero.mpr hs.card_ne_zero) hsum

end MvPolynomial
