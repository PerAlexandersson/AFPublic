/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.RoundingCount
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Ring.Rat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic

/-!
# Lower bounds for lattice points of dilates from a simplex

If a convex set `S` contains `d + 1` affinely independent points `p₀, …, p_d` and `q • pⱼ` is
integral for every `j`, then for every `s` the dilate `(q s) • S` contains the `C(s + d, d)`
distinct integral points `∑ⱼ cⱼ (q pⱼ)` with `cⱼ ∈ ℕ`, `∑ⱼ cⱼ = s`. A nonempty convex set
`S ⊆ ℚ^ι` with `d`-dimensional direction space has such points, with a common denominator `q`.

Comparing with an upper bound `|nS ∩ ℤ^ι| ≤ C n^e` gives `d ≤ e`. This is the growth form of
`dim P ≤ k - 1` in `docs/FlaggedSkewKostka/FORMALIZATION_PLAN.md`, Section 3.4, and it avoids
Ehrhart theory.

## Main declarations

* `LatticeCount.choose_le_encard_dilate_of_affineIndependent`: the bound from given points.
* `LatticeCount.choose_le_card_dilate`: the bound for a nonempty convex set of rational vectors.
* `LatticeCount.le_of_choose_le_mul_pow`: `C(s + d, d) ≤ C s^e` for large `s` forces `d ≤ e`.
* `LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le`: polynomial growth of lattice point
  counts of dilates of degree `e` bounds the dimension by `e`.
-/

public section

open Module Pointwise Filter

namespace LatticeCount

section General

variable {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype κ]

/-- Simplex lower bound. Let `S` be convex and let `p : κ → S` be affinely independent with
`#κ = d + 1` and `q • p j` integral for every `j`. Then for every `s` the dilate `(q s) • S` has
at least `C(s + d, d)` integral points. -/
theorem choose_le_encard_dilate_of_affineIndependent {S : Set (ι → K)} (hconv : Convex K S)
    {p : κ → ι → K} (hp : AffineIndependent K p) (hpS : ∀ j, p j ∈ S) {d : ℕ}
    (hκ : Fintype.card κ = d + 1) {q : ℕ} (hq : 0 < q) {m : κ → ι → ℤ}
    (hm : ∀ j i, (m j i : K) = q * p j i) (s : ℕ) :
    ((s + d).choose d : ℕ∞) ≤ (intPoints (((q * s : ℕ) : K) • S)).encard := by
  classical
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  -- the integral point with multiplicities `c`
  let Y : Sym κ s → ι → ℤ := fun c i => ∑ j, ((c : Multiset κ).count j : ℤ) * m j i
  have hsum : ∀ c : Sym κ s, ∑ j, (c : Multiset κ).count j = s := fun c => by
    simp_all
  have hY : ∀ c i, (Y c i : K) = q * ∑ j, ((c : Multiset κ).count j : K) * p j i := by
    intro c i
    simp only [Y, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmaps : Set.MapsTo Y Set.univ (intPoints (((q * s : ℕ) : K) • S)) := by
    intro c _
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain ⟨j₀⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by lia)
      have hc : ∀ j, (c : Multiset κ).count j = 0 := fun j ↦
        Finset.sum_eq_zero_iff.1 (hsum c) j (Finset.mem_univ j)
      rw [mem_intPoints, Nat.mul_zero, Nat.cast_zero]
      convert Set.smul_mem_smul_set (a := (0 : K)) (hpS j₀) using 1
      funext i
      simp [hY, hc]
    · have hsK : (s : K) ≠ 0 := by exact_mod_cast hs.ne'
      rw [mem_intPoints_smul_iff (by push_cast; exact mul_ne_zero hqK hsK)]
      have hmem := hconv.sum_mem (t := Finset.univ)
        (w := fun j => ((c : Multiset κ).count j : K) / s) (z := p)
        (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by rw [← Finset.sum_div, ← Nat.cast_sum, hsum c, div_self hsK])
        (fun j _ => hpS j)
      convert hmem using 1
      funext i
      rw [hY, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
  have hinj : Set.InjOn Y Set.univ := by
    intro c _ c' _ h
    let w : κ → K := fun j => ((c : Multiset κ).count j : K) - (c' : Multiset κ).count j
    have hw0 : ∑ j, w j = 0 := by
      simp only [w, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, sub_self]
    have hwp : Finset.univ.weightedVSub p w = (0 : ι → K) := by
      rw [Finset.weightedVSub_eq_linear_combination _ hw0]
      funext i
      have hi := congrArg (fun z : ι → ℤ => (z i : K)) h
      simp only [hY] at hi
      have hi' := mul_left_cancel₀ hqK hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, sub_mul,
        Finset.sum_sub_distrib, hi', sub_self, Pi.zero_apply]
    have hc : ∀ j, (c : Multiset κ).count j = (c' : Multiset κ).count j := fun j => by
      have := hp Finset.univ w hw0 hwp j (Finset.mem_univ j)
      simp only [w, sub_eq_zero] at this
      exact_mod_cast this
    exact Sym.coe_injective (Multiset.ext' hc)
  have hle := Set.encard_le_encard_of_injOn hmaps hinj
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Sym.card_sym_eq_choose, hκ] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [show d + 1 + s - 1 = s + d by lia, Nat.choose_symm_add]

end General

/-- Simplex lower bound for rational sets. If `S ⊆ ℚ^ι` is nonempty and convex with
`d = finrank ℚ (vectorSpan ℚ S)`, there is `q ≥ 1` such that every dilate `(q s) • S` has at
least `C(s + d, d)` integral points. -/
theorem choose_le_card_dilate {ι : Type*} [Finite ι] {S : Set (ι → ℚ)} (hconv : Convex ℚ S)
    (hne : S.Nonempty) :
    ∃ q : ℕ, 0 < q ∧ ∀ s : ℕ,
      ((s + finrank ℚ (vectorSpan ℚ S)).choose (finrank ℚ (vectorSpan ℚ S)) : ℕ∞) ≤
        (intPoints (((q * s : ℕ) : ℚ) • S)).encard := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, htS, hspan, hind⟩ := exists_affineIndependent ℚ (ι → ℚ) S
  have : Finite t := (finiteDimensional_iff_finite ℚ hind).mp inferInstance
  have := Fintype.ofFinite t
  have htne : t.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro ht
    rw [ht, eq_comm, AffineSubspace.span_empty, affineSpan_eq_bot] at hspan
    exact hne.ne_empty hspan
  have hcard : Fintype.card t = finrank ℚ (vectorSpan ℚ S) + 1 := by
    have hpos : 0 < Fintype.card t := Fintype.card_pos_iff.mpr htne.to_subtype
    have h := hind.finrank_vectorSpan (n := Fintype.card t - 1) (by lia)
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan] at h
    lia
  let A : Matrix t ι ℚ := fun j => j.val
  have hq : 0 < A.den := Nat.pos_of_ne_zero A.den_ne_zero
  have hm (j : t) (i : ι) : (A.num j i : ℚ) = A.den * (j : ι → ℚ) i := by
    simpa only [mul_comm] using
      (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den j i)
  exact ⟨A.den, hq, choose_le_encard_dilate_of_affineIndependent hconv hind (fun j => htS j.2)
    hcard hq hm⟩

/-- If `C(s + d, d) ≤ C s^e` for all large `s`, then `d ≤ e`. -/
theorem le_of_choose_le_mul_pow {d e C : ℕ} (h : ∀ᶠ s in atTop, (s + d).choose d ≤ C * s ^ e) :
    d ≤ e := by
  by_contra! hde
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  set s := max N (d.factorial * C + 1) with hs
  have hs1 : 1 ≤ s := le_max_of_le_right (by lia)
  have hch := hN s (le_max_left _ _)
  -- `s^d ≤ (s + 1)^d ≤ d! C(s + d, d)`
  have hfac : s.factorial * (s + 1) ^ d ≤ (s + d).factorial := Nat.factorial_mul_pow_le_factorial
  rw [← Nat.add_choose_mul_factorial_mul_factorial] at hfac
  have h₁ : (s + 1) ^ d ≤ (s + d).choose d * d.factorial :=
    Nat.le_of_mul_le_mul_left (hfac.trans (le_of_eq (by ring))) (Nat.factorial_pos s)
  have h₂ : s * s ^ e ≤ s ^ d := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hs1 hde
  have h₃ : s ^ d ≤ (s + 1) ^ d := Nat.pow_le_pow_left (by lia) d
  have h₄ : s * s ^ e ≤ (d.factorial * C) * s ^ e := by
    calc s * s ^ e ≤ (s + d).choose d * d.factorial := by lia
      _ ≤ C * s ^ e * d.factorial := Nat.mul_le_mul_right _ hch
      _ = (d.factorial * C) * s ^ e := by ring
  have h₅ := Nat.le_of_mul_le_mul_right h₄ (pow_pos (by lia) e)
  have : d.factorial * C + 1 ≤ s := le_max_right _ _
  lia

/-- Dimension bound from growth. If a nonempty convex set `S ⊆ ℚ^ι` satisfies
`|nS ∩ ℤ^ι| ≤ C n^e` for all large `n`, then `finrank ℚ (vectorSpan ℚ S) ≤ e`. -/
theorem finrank_vectorSpan_le_of_encard_dilate_le {ι : Type*} [Finite ι] {S : Set (ι → ℚ)}
    (hconv : Convex ℚ S) (hne : S.Nonempty) {C e : ℕ}
    (hle : ∀ᶠ n : ℕ in atTop, (intPoints ((n : ℚ) • S)).encard ≤ C * n ^ e) :
    finrank ℚ (vectorSpan ℚ S) ≤ e := by
  obtain ⟨q, hq, hq'⟩ := choose_le_card_dilate hconv hne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  refine le_of_choose_le_mul_pow (C := C * q ^ e) (eventually_atTop.mpr ⟨N, fun s hs => ?_⟩)
  have h₁ := hq' s
  have h₂ := hN (q * s) (by nlinarith)
  have h₃ : (((s + finrank ℚ (vectorSpan ℚ S)).choose (finrank ℚ (vectorSpan ℚ S)) : ℕ) : ℕ∞) ≤
      ((C * q ^ e * s ^ e : ℕ) : ℕ∞) := by
    refine h₁.trans (h₂.trans (le_of_eq ?_))
    push_cast
    ring
  exact_mod_cast h₃

end LatticeCount
