/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Degree.Defs
import AFPublic.Shared.Combinatorics.LatticePoints.SimplexGrowth
import AFPublic.Shared.Polynomials.BoundedInterpolation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.LatticePoints.CoordinateProjection
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The degree of an Ehrhart polynomial is the dimension

Let `P` be a nonempty rational polytope with `d = dim P` (the dimension of `vectorSpan ℚ P`).
If its Ehrhart function is eventually a polynomial `p`, then `deg p = d`. Both bounds come from
growth estimates, without volumes (`FORMALIZATION_PLAN.md`, Section 3.4):

* `|nP ∩ ℤ^M| ≤ (2B + 1)^d n^d` for `n ≥ 1`: a coordinate projection to `d` coordinates is
  injective on `P` (`LatticeCount.exists_injOn_coordProj`) and `P ⊆ [-B, B]^M`; hence
  `deg p ≤ d` (`Polynomial.natDegree_le_of_eventually_le`);
* `|qsP ∩ ℤ^M| ≥ C(s + d, d)` for a simplex of `d + 1` rational points of `P`; hence `d ≤ deg p`
  (`LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le`).

## Main declarations

* `RationalPolytope.finite_intPoints`: dilates have finitely many integral points.
* `RationalPolytope.ehrhart_le`: the bound `(2B + 1)^d n^d`.
* `RationalPolytope.ehrhart_degree_eq_dim`: `natDegree p = finrank ℚ (vectorSpan ℚ P)`.
-/

public section

open Pointwise Finset Module Filter Polynomial

namespace RationalPolytope

variable {M : Type*} [Fintype M]

private theorem abs_le_of_mem {P : RationalPolytope M} {B : ℕ}
    (hB : ∀ x ∈ P.toSet, ∀ j, |x j| ≤ B) {n : ℕ} (hn : 1 ≤ n) {z : M → ℤ}
    (hz : z ∈ LatticeCount.intPoints ((n : ℚ) • P.toSet)) (j : M) : |z j| ≤ B * n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [LatticeCount.mem_intPoints_smul_iff hnq.ne'] at hz
  have h : |(z j : ℚ) / n| ≤ B := hB _ hz j
  rw [abs_div, abs_of_pos hnq, div_le_iff₀ hnq] at h
  exact_mod_cast h

/-- The dilates `nP`, `n ≥ 1`, of a rational polytope have finitely many integral points. -/
theorem finite_intPoints (P : RationalPolytope M) {n : ℕ} (hn : 1 ≤ n) :
    (LatticeCount.intPoints ((n : ℚ) • P.toSet)).Finite := by
  classical
  obtain ⟨B, hB⟩ := P.exists_abs_le
  refine (Fintype.piFinset fun _ : M ↦ Icc (-((B : ℤ) * n)) (B * n)).finite_toSet.subset
    fun z hz ↦ ?_
  exact mem_coe.2 (Fintype.mem_piFinset.2 fun j ↦
    mem_Icc.2 (abs_le.mp (abs_le_of_mem hB hn hz j)))

/-- **Growth bound.** A rational polytope of dimension `d` has at most `C n^d` integral points
in `nP` for every `n ≥ 1`. -/
theorem ehrhart_le (P : RationalPolytope M) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → P.ehrhart n ≤ C * n ^ finrank ℚ (vectorSpan ℚ P.toSet) := by
  classical
  obtain ⟨B, hB⟩ := P.exists_abs_le
  obtain ⟨J, hJ, hinj⟩ := LatticeCount.exists_injOn_coordProj P.toSet
  refine ⟨(2 * B + 1) ^ finrank ℚ (vectorSpan ℚ P.toSet), fun n hn ↦ ?_⟩
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : Finset (J → ℤ),
      T = Fintype.piFinset fun _ ↦ Icc (-((B : ℤ) * n)) (B * n) := ⟨_, rfl⟩
  have h₁ : P.ehrhart n ≤ (T : Set (J → ℤ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun z j ↦ z j) (fun z hz ↦ ?_) (fun z hz z' hz' h ↦ ?_)
      T.finite_toSet
    · rw [mem_coe, hT]
      exact Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 (abs_le.mp (abs_le_of_mem hB hn hz j))
    · rw [LatticeCount.mem_intPoints_smul_iff hnq.ne'] at hz hz'
      have := hinj hz hz' (by
        ext j
        simp only [LatticeCount.coordProj_apply]
        rw [show z j = z' j from congrFun h j])
      funext j
      have h' : (z j : ℚ) / n = (z' j : ℚ) / n := congrFun this j
      exact_mod_cast (div_left_inj₀ hnq.ne').mp h'
  have h₂ : (T : Set (J → ℤ)).ncard = (2 * B * n + 1) ^ finrank ℚ (vectorSpan ℚ P.toSet) := by
    rw [hT, Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ,
      Fintype.card_coe, hJ, show (B : ℤ) * n + 1 - -((B : ℤ) * n) = ((2 * B * n + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
  rw [h₂] at h₁
  refine h₁.trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- A polynomial is bounded by `C n^(natDegree p)` at all natural numbers `n ≥ 1`. -/
private theorem exists_eval_le (p : ℚ[X]) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → p.eval (n : ℚ) ≤ C * (n : ℚ) ^ p.natDegree := by
  refine ⟨⌈∑ i ∈ range (p.natDegree + 1), |p.coeff i|⌉₊, fun n hn ↦ ?_⟩
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [eval_eq_sum_range]
  calc ∑ i ∈ range (p.natDegree + 1), p.coeff i * (n : ℚ) ^ i
      ≤ ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * (n : ℚ) ^ p.natDegree := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
        calc p.coeff i * (n : ℚ) ^ i ≤ |p.coeff i| * (n : ℚ) ^ i :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |p.coeff i| * (n : ℚ) ^ p.natDegree :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' hi') (abs_nonneg _)
    _ = (∑ i ∈ range (p.natDegree + 1), |p.coeff i|) * (n : ℚ) ^ p.natDegree := by
        rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-- **Degree equals dimension.** If the Ehrhart function of a nonempty rational polytope `P` is
eventually a polynomial `p`, then `natDegree p = dim P`. -/
theorem ehrhart_degree_eq_dim (P : RationalPolytope M) (hne : P.toSet.Nonempty) {p : ℚ[X]}
    (hp : ∀ᶠ n : ℕ in atTop, (P.ehrhart n : ℚ) = p.eval (n : ℚ)) :
    p.natDegree = finrank ℚ (vectorSpan ℚ P.toSet) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC⟩ := P.ehrhart_le
    refine natDegree_le_of_eventually_le (C := (C : ℚ)) ?_
    filter_upwards [hp, eventually_ge_atTop 1] with n hn h1
    rw [← hn, abs_of_nonneg (by positivity)]
    exact_mod_cast hC n h1
  · obtain ⟨C, hC⟩ := exists_eval_le p
    refine LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le P.convex_toSet hne
      (C := C) ?_
    filter_upwards [hp, eventually_ge_atTop 1] with n hn h1
    rw [← (P.finite_intPoints h1).cast_ncard_eq]
    change ((P.ehrhart n : ℕ) : ℕ∞) ≤ _
    have h : (P.ehrhart n : ℚ) ≤ C * (n : ℚ) ^ p.natDegree := by
      simp_all
    exact_mod_cast (by exact_mod_cast h : P.ehrhart n ≤ C * n ^ p.natDegree)

end RationalPolytope

end
