/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import AFPublic.Shared.LinearAlgebra.Matrix.DoubleAdjugate

/-!
# A supporting prime for a matrix class after localization

The double adjugate detects a matrix class that survives after clearing powers
of a chart equation. A coordinate colon ideal then supplies a minimal prime.
-/

public section

namespace Matrix

/-- If no power of the chart equation makes a matrix class a boundary, a coordinate
colon has a minimal prime avoiding the chart equation and containing every scalar
that makes the class a boundary. -/
theorem exists_support_of_nonboundary {R I J : Type} [CommRing R] [IsDomain R]
    [DecompositionMonoid R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I I R) (N : Matrix J J R) (H : Matrix I J R)
    (hf : M.det ≠ 0) (hg : N.det ≠ 0) (hc : IsRelPrime M.det N.det)
    (s : R) (hn : ¬ ∃ (n : ℕ) (S T : Matrix I J R), s ^ n • H = M * S + T * N) :
    ∃ i j, ∃ P : Ideal R,
      P ∈ ((Ideal.span {M.det, N.det} : Ideal R).colon
        {(M.adjugate * H * N.adjugate) i j}).minimalPrimes ∧
      s ∉ P ∧ M.det ∈ P ∧ N.det ∈ P ∧
      ∀ r : R, (∃ S T : Matrix I J R, r • H = M * S + T * N) → r ∈ P := by
  classical
  let L : Ideal R := Ideal.span {M.det, N.det}
  let D := M.adjugate * H * N.adjugate
  let C (i : I) (j : J) := L.colon {D i j}
  have hboundary (r : R) :
      (∀ i j, r ∈ C i j) ↔ ∃ S T : Matrix I J R, r • H = M * S + T * N := by
    rw [← double_adjugate_mem_pair_iff M N hf hg hc]
    simp only [C, Submodule.mem_colon_singleton, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, D, L]
  have hentry : ∃ i j, s ∉ (C i j).radical := by
    by_contra h
    have hrad (i : I) (j : J) : s ∈ (C i j).radical := by
      by_contra hi
      exact h ⟨i, j, hi⟩
    choose n hnmem using fun i j ↦ Ideal.mem_radical_iff.mp (hrad i j)
    let b := Finset.univ.sup fun i ↦ Finset.univ.sup (n i)
    refine hn ⟨b, (hboundary (s ^ b)).mp fun i j ↦ ?_⟩
    have hij : n i j ≤ b := (Finset.le_sup (f := n i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i ↦ Finset.univ.sup (n i)) (Finset.mem_univ i))
    exact Ideal.mem_of_dvd _ (pow_dvd_pow s hij) (hnmem i j)
  obtain ⟨i, j, hij⟩ := hentry
  have hsupp : ∃ P ∈ (C i j).minimalPrimes, s ∉ P := by
    by_contra h
    apply hij
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P hP
    by_contra hs
    exact h ⟨P, hP, hs⟩
  obtain ⟨P, hP, hs⟩ := hsupp
  have hCP : C i j ≤ P := (show (C i j).IsMinimalPrime P from hP).le
  have hLP : L ≤ P := Ideal.le_colon.trans hCP
  refine ⟨i, j, P, hP, hs, hLP (Ideal.subset_span (by simp)),
    hLP (Ideal.subset_span (by simp)), ?_⟩
  exact fun r hr ↦ hCP ((hboundary r).mpr hr i j)

end Matrix
