/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Total degree bounds a scaling weight

On a scalar line through a nonzero value, homogeneous components produce a univariate
polynomial of degree at most the total degree. A scaling identity on the nonzero elements
of an infinite subfield then fixes the degree along this line.
-/

public section

namespace MvPolynomial

/-- A nonzero polynomial that scales with an integer weight has total degree at least
that weight. -/
theorem weight_le_totalDegree_of_scale {σ k L : Type} [Field k] [Infinite k] [Field L]
    [Algebra k L] {f : MvPolynomial σ L} {w : ℤ} (hne : f ≠ 0)
    (hscale : ∀ (t : kˣ) (z : σ → L),
      eval (fun i ↦ algebraMap k L (t : k) * z i) f =
        algebraMap k L (t : k) ^ w * eval z f) :
    w ≤ (f.totalDegree : ℤ) := by
  by_cases hw : w ≤ 0
  · exact hw.trans (Int.natCast_nonneg _)
  let n := w.toNat
  have hn : (n : ℤ) = w := Int.toNat_of_nonneg (le_of_lt (lt_of_not_ge hw))
  let : Infinite L := Infinite.of_injective (algebraMap k L) (algebraMap k L).injective
  obtain ⟨z, hz⟩ : ∃ z : σ → L, eval z f ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.funext fun z ↦ by simpa only [map_zero] using h z)
  let q : Polynomial L := ∑ m ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (eval z (homogeneousComponent m f)) * Polynomial.X ^ m
  have hqdeg : q.natDegree ≤ f.totalDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  have heval (a : L) : q.eval a = eval (a • z) f := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(homogeneousComponent_isHomogeneous m f).eval_smul, mul_comm]
  have heq : q = Polynomial.C (eval z f) * Polynomial.X ^ n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).image
      (algebraMap k L).injective.injOn).mono
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : t ≠ 0 := by simpa using ht.2
    have hs := hscale (Units.mk0 t ht₀) z
    rw [← hn, zpow_natCast] at hs
    change q.eval (algebraMap k L t) =
      (Polynomial.C (eval z f) * Polynomial.X ^ n).eval (algebraMap k L t)
    rw [heval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm (eval z f)]
    change eval (fun i ↦ algebraMap k L t * z i) f = _
    simpa only [Units.val_mk0] using hs
  rw [heq, Polynomial.natDegree_C_mul_X_pow _ _ hz] at hqdeg
  rw [← hn]
  exact_mod_cast hqdeg

end MvPolynomial
