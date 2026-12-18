/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import AFPublic.Shared.Combinatorics.GelfandTsetlin.Tableau
public import AFPublic.Shared.LatticePaths.FlaggedKostka
public import AFPublic.Shared.Combinatorics.GelfandTsetlin.Box

/-!
# Stretching flagged GT polytopes

The flagged polytope `P = P(λ/μ, α; a, b)` lives in `ℚ^{(m+1) r}` (it is a rational polytope,
in general not a lattice polytope).  Its dilations are the polytopes of the stretched data,
`(n : ℚ) • P(λ/μ, α) = P(nλ/nμ, nα)` for `n ≠ 0` (`SkewGT.natCast_smul_polytope`), and
integral points of the polytope of integral data are integral patterns
(`SkewGT.mem_polytope_intCast`).  With
`SkewGT.card_polytope_int` this gives the stretching correspondence (`PROOF.md`, Section 1,
`eq:ehrhart`):

`|nP ∩ ℤ^M| = K_{nλ/nμ, nα}(a, b)` for `n ≥ 1` (`SkewGT.card_intPoints_nsmul`).
-/

public section

open Finset LatticePath
open scoped Pointwise

namespace SkewGT

variable {m r : ℕ}

section Smul

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Patterns are closed under scaling by nonnegative scalars. -/
theorem isPattern_smul {lam μ : Fin r → K} {x : Fin (m + 1) × Fin r → K}
    (hx : IsPattern lam μ x) {c : K} (hc : 0 ≤ c) : IsPattern (c • lam) (c • μ) (c • x) where
  zero_level j := by simp [hx.zero_level j]
  last_level j := by simp [hx.last_level j]
  le_succ i j := by simpa using mul_le_mul_of_nonneg_left (hx.le_succ i j) hc
  succ_le i j j' h := by simpa using mul_le_mul_of_nonneg_left (hx.succ_le i j j' h) hc

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Content commutes with scalar multiplication. -/
theorem content_smul (x : Fin (m + 1) × Fin r → K) (c : K) : content (c • x) = c • content x := by
  ext i
  simp only [content, Pi.smul_apply, smul_eq_mul, mul_sum, mul_sub]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Flag boxes scale with the shape. -/
theorem flagBox_smul (lam μ : Fin r → K) (a b : Fin r → ℕ) (c : K) :
    (flagBox (c • lam) (c • μ) a b : (Fin (m + 1) × Fin r → K) × _) = c • flagBox lam μ a b := by
  ext γ <;> simp only [flagBox, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> split_ifs <;> rfl

/-- Boxes scale by nonnegative scalars. -/
theorem inBox_smul {B : (Fin (m + 1) × Fin r → K) × (Fin (m + 1) × Fin r → K)}
    {x : Fin (m + 1) × Fin r → K} (hx : InBox B x) {c : K} (hc : 0 ≤ c) :
    InBox (c • B) (c • x) :=
  ⟨fun γ => by simpa using mul_le_mul_of_nonneg_left (hx.1 γ) hc,
    fun γ => by simpa using mul_le_mul_of_nonneg_left (hx.2 γ) hc⟩

/-- Flagged polytopes scale: `x ∈ P(λ/μ, α)` gives `c • x ∈ P(cλ/cμ, cα)` for `c ≥ 0`. -/
theorem smul_mem_polytope {lam μ : Fin r → K} {α : Fin m → K} {a b : Fin r → ℕ}
    {x : Fin (m + 1) × Fin r → K} (hx : x ∈ polytope lam μ α a b) {c : K} (hc : 0 ≤ c) :
    c • x ∈ polytope (c • lam) (c • μ) (c • α) a b := by
  refine ⟨isPattern_smul hx.1 hc, by rw [content_smul, hx.2.1], ?_⟩
  rw [flagBox_smul]
  exact inBox_smul hx.2.2 hc

/-- **Dilation of flagged polytopes**: `n P(λ/μ, α; a, b) = P(nλ/nμ, nα; a, b)` for `n ≠ 0`.
The dilation is the pointwise scaling `(n : K) • P`. -/
theorem natCast_smul_polytope (lam μ : Fin r → K) (α : Fin m → K) (a b : Fin r → ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    (n : K) • polytope lam μ α a b = polytope (n • lam) (n • μ) (n • α) a b := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Nat.cast_smul_eq_nsmul K]
    exact nsmul_mem_polytope hy n
  · intro hx
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    refine ⟨(n : K)⁻¹ • x, ?_, ?_⟩
    · have := smul_mem_polytope hx (c := (n : K)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg n))
      simpa only [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn', one_smul] using this
    · rw [smul_smul, mul_inv_cancel₀ hn', one_smul]

end Smul

section Cast

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An integral array is a pattern iff its image over an ordered field is. -/
theorem isPattern_intCast_iff {lam μ : Fin r → ℤ} {z : Fin (m + 1) × Fin r → ℤ} :
    IsPattern (fun j => (lam j : K)) (fun j => (μ j : K)) (fun γ => (z γ : K)) ↔
      IsPattern lam μ z := by
  constructor <;> intro h <;>
    exact ⟨fun j => by exact_mod_cast h.zero_level j, fun j => by exact_mod_cast h.last_level j,
      fun i j => by exact_mod_cast h.le_succ i j,
      fun i j j' hj => by exact_mod_cast h.succ_le i j j' hj⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Content commutes with the cast from `ℤ`. -/
theorem content_intCast (z : Fin (m + 1) × Fin r → ℤ) (i : Fin m) :
    content (fun γ => (z γ : K)) i = ((content z i : ℤ) : K) := by
  simp [content]

/-- The flag pins of an integral array are the flag pins of its image over an ordered field. -/
theorem inBox_flagBox_intCast_iff {lam μ : Fin r → ℤ} (a b : Fin r → ℕ)
    {z : Fin (m + 1) × Fin r → ℤ} :
    InBox (flagBox (fun j => (lam j : K)) (fun j => (μ j : K)) a b) (fun γ => (z γ : K)) ↔
      InBox (flagBox lam μ a b) z := by
  simp only [inBox_iff, flagBox]
  refine forall_congr' fun γ => ?_
  split_ifs <;> simp only [Int.cast_le]

/-- Integral points of the flagged polytope of integral data are its integral patterns. -/
theorem mem_polytope_intCast {lam μ : Fin r → ℤ} {α : Fin m → ℤ} {a b : Fin r → ℕ}
    {z : Fin (m + 1) × Fin r → ℤ} :
    (fun γ => (z γ : K)) ∈ polytope (fun j => (lam j : K)) (fun j => (μ j : K))
        (fun i => (α i : K)) a b ↔ z ∈ polytope lam μ α a b := by
  simp only [mem_polytope, isPattern_intCast_iff, inBox_flagBox_intCast_iff, funext_iff,
    content_intCast, Int.cast_inj]

end Cast

/-- **Stretching.**  For a skew shape `λ/μ`, flags with `1 ≤ a_j`, `b_j ≤ m` and a content `α`
supported on the letters `1, …, m`, the integral points of the dilated rational polytope
`n P(λ/μ, α; a, b)` are counted by the flagged skew Kostka number `K_{nλ/nμ, nα}(a, b)` for every
`n ≥ 1` (`PROOF.md`, Section 1, `eq:ehrhart`). -/
theorem card_intPoints_nsmul {lam μ a b : Fin r → ℕ} (hlam : Antitone lam) (hμ : Antitone μ)
    (hμlam : μ ≤ lam) (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, b j ≤ m) (α : ℕ →₀ ℕ)
    (hα : ∀ k, k = 0 ∨ m < k → α k = 0) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {z : Fin (m + 1) × Fin r → ℤ // (fun γ => (z γ : ℚ)) ∈
        (n : ℚ) • polytope (fun j => (lam j : ℚ)) (fun j => (μ j : ℚ))
          (fun i : Fin m => (α (i + 1) : ℚ)) a b} =
      flaggedSkewKostka (n • lam) (n • μ) a b (n • α) := by
  have hP : (n : ℚ) • polytope (fun j => (lam j : ℚ)) (fun j => (μ j : ℚ))
      (fun i : Fin m => (α (i + 1) : ℚ)) a b =
      polytope (fun j => ((((n • lam) j : ℕ) : ℤ) : ℚ)) (fun j => ((((n • μ) j : ℕ) : ℤ) : ℚ))
        (fun i : Fin m => ((((n • α) (i + 1) : ℕ) : ℤ) : ℚ)) a b := by
    rw [natCast_smul_polytope _ _ _ _ _ (by lia)]
    congr 1 <;> funext <;> simp
  rw [hP]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun z => mem_polytope_intCast)]
  refine card_polytope_int (fun i j h => ?_) (fun i j h => ?_) (fun j => ?_) ha hb (n • α)
    (fun k hk => by simp [hα k hk])
  · simpa using Nat.mul_le_mul_left n (hlam h)
  · simpa using Nat.mul_le_mul_left n (hμ h)
  · simpa using Nat.mul_le_mul_left n (hμlam j)

end SkewGT
