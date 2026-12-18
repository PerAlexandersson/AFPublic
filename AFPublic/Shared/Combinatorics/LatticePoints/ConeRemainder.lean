/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.FixedNormals
import AFPublic.Shared.Combinatorics.LatticePoints.SimultaneousRounding
import Mathlib.Tactic

/-!
# Subtracting a common level by simultaneous rounding

For `lem:subtract` in the LR guide, round a bounded multiple of the normalized
point. Each integral slack is within half a unit of a nonnegative number, so it
lies between zero and twice that number. This gives a common level independent
of both the right sides and the number of lattice points.
-/

public section

namespace LatticeCount

open scoped Pointwise

variable {d : ℕ} {ι : Type}

private theorem slack_bounds (v : ℚ) (z : ℤ) (hv : 0 ≤ v) (hz : |v - z| < 1 / 2) :
    0 ≤ (z : ℚ) ∧ (z : ℚ) ≤ 2 * v := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hz
  have hn : -1 < z := by exact_mod_cast (show (-1 : ℚ) < z by linarith)
  have h : 0 ≤ z := by lia
  refine ⟨by exact_mod_cast h, ?_⟩
  rcases h.eq_or_lt with he | hp
  · rw [← he, Int.cast_zero]
    positivity
  have : (1 : ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by lia)
  linarith

/-- A common multiple of the small denominators works for every system with
these normal bounds. At level `2 * m` subtraction already works. -/
theorem subtract_of_bounded_normals (A : ι → Fin d → ℤ) (b : ι → ℤ)
    (Q : Set (Fin d → ℚ)) (hQ : ∀ x, x ∈ Q ↔ ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i)
    (L : ℕ) (hA : ∀ i j, |A i j| ≤ (L : ℤ)) {m n : ℕ} (hm : 0 < m)
    (hd : ∀ q : ℕ, 0 < q → q ≤ (2 * d * L + 1) ^ d → q ∣ m) (hn : 2 * m ≤ n)
    (x : Fin d → ℚ) (hx : x ∈ (n : ℚ) • Q) :
    ∃ y ∈ (m : ℚ) • Q, (∀ j, ∃ z : ℤ, (z : ℚ) = y j) ∧
      x - y ∈ ((n - m : ℕ) : ℚ) • Q := by
  have mem (r : ℕ) (hr : 0 < r) (u : Fin d → ℚ) :
      u ∈ (r : ℚ) • Q ↔ ∀ i, ∑ j, (A i j : ℚ) * u j ≤ r * (b i : ℚ) := by
    have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr'.ne', hQ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (A _ _ : ℚ) (r : ℚ)⁻¹,
      ← Finset.mul_sum, inv_mul_le_iff₀ hr']
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨q, hq, hbound, z, _, hz⟩ := exists_rounding u L
  obtain ⟨r, hr⟩ := hd q hq hbound
  let y (j : Fin d) : ℚ := r * (z j : ℚ)
  have hs (i : ι) :
      0 ≤ m * (b i : ℚ) - ∑ j, (A i j : ℚ) * y j ∧
      m * (b i : ℚ) - ∑ j, (A i j : ℚ) * y j ≤
        n * ((b i : ℚ) - ∑ j, (A i j : ℚ) * u j) := by
    have hv := sub_nonneg.mpr ((hQ u).mp hu i)
    have h := slack_bounds (q * ((b i : ℚ) - ∑ j, (A i j : ℚ) * u j))
      ((q : ℤ) * b i - ∑ j, A i j * z j) (mul_nonneg (by positivity) hv) (by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub, sub_sub_sub_cancel_left,
          abs_sub_comm]
        exact hz _ (hA i))
    have he : m * (b i : ℚ) - ∑ j, (A i j : ℚ) * y j =
        r * (((q : ℤ) * b i - ∑ j, A i j * z j : ℤ) : ℚ) := by
      rw [hr]
      simp only [y, mul_left_comm (A _ _ : ℚ) (r : ℚ), ← Finset.mul_sum]
      push_cast
      ring
    rw [he]
    refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
    refine (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℚ) r)).trans ?_
    have hnr : (2 : ℚ) * (q * (r : ℚ)) ≤ n := by exact_mod_cast (hr ▸ hn : 2 * (q * r) ≤ n)
    convert mul_le_mul_of_nonneg_right hnr hv using 1
    ring
  refine ⟨y, (mem m hm _).mpr (fun i ↦ sub_nonneg.mp (hs i).1), ?_, ?_⟩
  · exact fun j ↦ ⟨r * z j, by simp [y]⟩
  rw [mem _ (by lia)]
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm (A _ _ : ℚ) (n : ℚ), ← Finset.mul_sum, Nat.cast_sub (show m ≤ n by lia)]
  linarith [(hs i).2]

/-- Above a linear threshold one can subtract an integral point of
any prescribed positive level divisible by a common denominator. -/
theorem exists_subtraction_level [Finite ι] (A : ι → Fin d → ℤ) (b : ι → ℤ)
    (Q : Set (Fin d → ℚ)) (hQ : ∀ x, x ∈ Q ↔ ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i) :
    ∃ e B : ℕ, 0 < e ∧ 0 < B ∧ ∀ m : ℕ, e ∣ m → ∀ n : ℕ, m * B < n →
      ∀ x ∈ (n : ℚ) • Q, ∃ y ∈ (m : ℚ) • Q, (∀ j, ∃ z : ℤ, (z : ℚ) = y j) ∧
        x - y ∈ ((n - m : ℕ) : ℚ) • Q := by
  classical
  let _ := Fintype.ofFinite ι
  let L := Finset.univ.sup fun p : ι × Fin d ↦ (A p.1 p.2).natAbs
  have hA (i j) : |A i j| ≤ (L : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := fun p : ι × Fin d ↦ (A p.1 p.2).natAbs)
      (Finset.mem_univ (i, j)))
  refine ⟨((2 * d * L + 1) ^ d).factorial, 2, Nat.factorial_pos _, by decide,
    fun m hm n hn x hx ↦ ?_⟩
  by_cases hm' : m = 0
  · subst m
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨0, ⟨u, hu, zero_smul _ _⟩, fun _ ↦ ⟨0, by simp⟩, ?_⟩
    simpa using (show (n : ℚ) • u ∈ (n : ℚ) • Q from ⟨u, hu, rfl⟩)
  exact subtract_of_bounded_normals A b Q hQ L hA (Nat.pos_of_ne_zero hm')
    (fun _ hq hb ↦ (Nat.dvd_factorial hq hb).trans hm) (by lia) x hx

/-- Subtraction in any compressed lattice. The level depends only on the
dimension and the bound on the normals, even for an infinite list of cuts. -/
theorem modSet_subtract_of_bounded_normals {L m n : ℕ}
    (T : Set ((Fin d → ℤ) × ℤ)) (hT : IsSmallSystem L T) (S : Set (Fin d → ℤ))
    (hm : 0 < m) (hd : ∀ q : ℕ, 0 < q → q ≤ (2 * d * L + 1) ^ d → q ∣ m)
    (hn : 2 * m ≤ n) (x : Fin d → ℚ) (hx : x ∈ modSet (cutSet T) S n) :
    ∃ y ∈ modSet (cutSet T) S m, x - y ∈ modSet (cutSet T) S (n - m) := by
  obtain ⟨y, hy, hi, hxy⟩ := subtract_of_bounded_normals
    (fun t : T ↦ t.val.1) (fun t ↦ t.val.2) (cutSet T)
    (fun _ ↦ ⟨fun h t ↦ h _ t.property, fun h t ht ↦ h ⟨t, ht⟩⟩)
    L (fun t ↦ (hT _ t.property).1) hm hd hn x hx.1
  have hl (s : Fin d → ℤ) : ∃ t : ℤ, ∑ i, (s i : ℚ) * y i = t := by
    choose z hz using hi
    refine ⟨∑ i, s i * z i, ?_⟩
    simp only [Int.cast_sum, Int.cast_mul, hz]
  refine ⟨y, ⟨hy, fun s _ => hl s⟩, hxy, fun s hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := hx.2 s hs
  obtain ⟨c, hc⟩ := hl s
  exact ⟨a - c, by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha, hc, Int.cast_sub]⟩

/-- The same level works for every compressed cut set, independently of
the bound `k` on its number of lattice points. -/
theorem exists_uniform_cone_remainder (d L k : ℕ) :
    ∃ e B : ℕ, 0 < e ∧ e ≤ B ∧
      ∀ T : Set ((Fin d → ℤ) × ℤ), IsSmallSystem L T → IsBoxBounded (cutSet T) →
      (intPoints (cutSet T)).ncard ≤ k → ∀ S : Set (Fin d → ℤ), ∀ n : ℕ, B < n →
      ∀ x ∈ modSet (cutSet T) S n, ∃ y ∈ modSet (cutSet T) S e,
        x - y ∈ modSet (cutSet T) S (n - e) := by
  let m := ((2 * d * L + 1) ^ d).factorial
  exact ⟨m, 2 * m, Nat.factorial_pos _, by lia, fun T hT _ _ S _ hn ↦
    modSet_subtract_of_bounded_normals T hT S (Nat.factorial_pos _)
      (fun _ ↦ Nat.dvd_factorial) hn.le⟩

end LatticeCount
