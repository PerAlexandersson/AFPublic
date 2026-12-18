/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.LatticePoints.CoordinateProjection
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Counting lattice points of dilates under coordinatewise rounding

Let `S ⊆ ι → K` be a set of vectors over an ordered field with a floor function (`ℚ` or `ℝ`).
We say that `S` has the *rounding property* if every point `x ∈ S` can be rounded
coordinatewise to an integral point of `S`, that is, to `z ∈ S ∩ ℤ^ι` with
`⌊x i⌋ ≤ z i ≤ ⌈x i⌉` for every coordinate `i`. No convexity is needed for the counting bound.

If `S` has the rounding property, has `k` integral points and its direction space
`vectorSpan K S` has dimension `d`, then for every `n ≥ 1`

`|nS ∩ ℤ^ι| ≤ k (2n - 1)^d`.

This is the abstract form of `prop:count` (`docs/FlaggedSkewKostka/PROOF.md`, Proposition 3.2),
the first formal target named in Section 10 there. For an integral point `G` of `nS`, round
`G / n` to an integral point `A` of `S`; then every coordinate of `G - nA` lies in
`[-(n-1), n-1]`, and `G` is determined by `A` and the coordinates of `G - nA` in a coordinate
projection that is injective on `S`.

## Main declarations

* `LatticeCount.intPoints S`: the integral vectors whose image lies in `S`.
* `LatticeCount.HasRounding S`: the coordinatewise rounding property.
* `LatticeCount.abs_sub_mul_le_of_floor_le`: the rounding residual `|G - nA| ≤ n - 1`.
* `LatticeCount.card_dilate_le`: the counting bound `k (2n - 1)^d`.
* `LatticeCount.finite_intPoints_dilate`: dilates have finitely many integral points.
-/

@[expose] public section

open Module

namespace LatticeCount

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The integral points of a set `S ⊆ ι → K`, as integer vectors. -/
def intPoints (S : Set (ι → K)) : Set (ι → ℤ) := {z | (fun i => (z i : K)) ∈ S}

/-- The *coordinatewise rounding property*: every point `x ∈ S` has an integral point `z` of `S`
with `⌊x i⌋ ≤ z i ≤ ⌈x i⌉` for every coordinate `i`. This is `lem:round` for skew GT
polytopes. -/
def HasRounding (S : Set (ι → K)) : Prop :=
  ∀ x ∈ S, ∃ z ∈ intPoints S, ∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉

end LatticeCount

end

public section

open Module Pointwise

namespace LatticeCount

section Field

variable {K ι : Type*} [Field K]

/-- Membership in `intPoints S` is membership of the image in `S`. -/
theorem mem_intPoints {S : Set (ι → K)} {z : ι → ℤ} :
    z ∈ intPoints S ↔ (fun i => (z i : K)) ∈ S := Iff.rfl

/-- An integer vector `z` is an integral point of the dilate `n • S`, `n ≠ 0`, if and only if
`z / n` lies in `S`. -/
theorem mem_intPoints_smul_iff {S : Set (ι → K)} {n : K} (hn : n ≠ 0) {z : ι → ℤ} :
    z ∈ intPoints (n • S) ↔ (fun i => (z i : K) / n) ∈ S := by
  rw [mem_intPoints, Set.mem_smul_set_iff_inv_smul_mem₀ hn]
  constructor <;> intro h <;> convert h using 1 <;> funext i <;>
    simp [div_eq_inv_mul]

end Field

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- A rounding of `z / n` gives a residual of absolute value at most `n - 1`: if
`⌊z / n⌋ ≤ a ≤ ⌈z / n⌉` then `|z - n a| ≤ n - 1`. This is the second half of `lem:round`. -/
theorem abs_sub_mul_le_of_floor_le {n : ℕ} (hn : 0 < n) {z a : ℤ}
    (h₁ : ⌊(z : K) / n⌋ ≤ a) (h₂ : a ≤ ⌈(z : K) / n⌉) : |z - n * a| ≤ n - 1 := by
  have hnK : (0 : K) < n := by exact_mod_cast hn
  have hlo : (z : K) / n - 1 < a :=
    (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast h₁)
  have hhi : (a : K) < (z : K) / n + 1 :=
    (show (a : K) ≤ ⌈(z : K) / n⌉ by exact_mod_cast h₂).trans_lt (Int.ceil_lt_add_one _)
  have hlo' : z - n < n * a := by
    have := mul_lt_mul_of_pos_left hlo hnK
    rw [mul_sub, mul_div_cancel₀ _ hnK.ne', mul_one] at this
    exact_mod_cast this
  have hhi' : n * a < z + n := by
    have := mul_lt_mul_of_pos_left hhi hnK
    rw [mul_add, mul_div_cancel₀ _ hnK.ne', mul_one] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> lia

/-- The box of residuals `[-(n-1), n-1]^J`. -/
private abbrev residualBox [DecidableEq ι] (J : Finset ι) (n : ℕ) : Finset (J → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)

/-- The record of an integral point `z` of `n • S`: a rounding `A` of `z / n` and the residual
coordinates `(z - n A)|_J`. Records lie in `(S ∩ ℤ^ι) × [-(n-1), n-1]^J` and determine `z`. -/
private theorem exists_record [DecidableEq ι] {S : Set (ι → K)} (hS : HasRounding S)
    (hfin : (intPoints S).Finite) {J : Finset ι} (hinj : Set.InjOn (coordProj J) S) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ f : (ι → ℤ) → (ι → ℤ) × (J → ℤ),
      Set.MapsTo f (intPoints ((n : K) • S)) ↑(hfin.toFinset ×ˢ residualBox J n) ∧
      Set.InjOn f (intPoints ((n : K) • S)) := by
  choose! r hrS hr using hS
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
  refine ⟨fun z => (r fun i => (z i : K) / n, fun j => z j - n * r (fun i => (z i : K) / n) j),
    fun z hz => ?_, fun z hz z' hz' h => ?_⟩
  · rw [mem_intPoints_smul_iff hn0] at hz
    rw [Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset, Fintype.mem_piFinset]
    refine ⟨hrS _ hz, fun j => ?_⟩
    rw [Finset.mem_Icc, ← abs_le]
    exact abs_sub_mul_le_of_floor_le (K := K) (by lia) (hr _ hz j).1 (hr _ hz j).2
  · rw [mem_intPoints_smul_iff hn0] at hz hz'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hJ : coordProj J (fun i => (z i : K) / n) = coordProj J (fun i => (z' i : K) / n) := by
      funext j
      have := congrFun h₂ j
      rw [h₁] at this
      simp [show z j = z' j by lia]
    funext i
    have hi := congrFun (hinj hz hz' hJ) i
    rw [div_left_inj₀ hn0] at hi
    exact_mod_cast hi

variable [Finite ι]

/-- Counting bound (`prop:count`, abstract form). If `S` has the coordinatewise rounding property
and finitely many integral points, then for `n ≥ 1` the dilate `n • S` has at most
`k (2n - 1)^d` integral points, where `k` is the number of integral points of `S` and
`d = finrank K (vectorSpan K S)`. -/
theorem card_dilate_le {S : Set (ι → K)} (hS : HasRounding S) (hfin : (intPoints S).Finite)
    {n : ℕ} (hn : 1 ≤ n) :
    (intPoints ((n : K) • S)).ncard ≤
      (intPoints S).ncard * (2 * n - 1) ^ finrank K (vectorSpan K S) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨J, hJ, hinj⟩ := exists_injOn_coordProj S
  obtain ⟨f, hmaps, hinjOn⟩ := exists_record hS hfin hinj hn
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinjOn (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  refine hle.trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, hJ, Int.card_Icc, Set.ncard_eq_toFinset_card _ hfin]
  congr 2
  lia

/-- Under the hypotheses of `card_dilate_le`, every dilate `n • S`, `n ≥ 1`, has finitely many
integral points. -/
theorem finite_intPoints_dilate {S : Set (ι → K)} (hS : HasRounding S)
    (hfin : (intPoints S).Finite) {n : ℕ} (hn : 1 ≤ n) :
    (intPoints ((n : K) • S)).Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨J, -, hinj⟩ := exists_injOn_coordProj S
  obtain ⟨f, hmaps, hinjOn⟩ := exists_record hS hfin hinj hn
  exact Set.Finite.of_injOn hmaps hinjOn (Finset.finite_toSet _)

end LatticeCount
