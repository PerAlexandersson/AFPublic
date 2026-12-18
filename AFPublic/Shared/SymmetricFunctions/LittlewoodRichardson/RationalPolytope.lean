/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Polytope
public import AFPublic.Shared.Combinatorics.LatticePoints.RationalPolytope
import Mathlib.Tactic

/-!
# The Littlewood–Richardson polytope as a rational polytope

The Littlewood–Richardson polytope `SkewGT.lrPolytope` of integral data, written as a
`RationalPolytope` with explicit integral inequalities.

## Main declarations

* `SkewGT.LRIneq`, `SkewGT.lrRow`, `SkewGT.lrBound`: the defining inequalities.
* `SkewGT.lrRationalPolytope`, with `SkewGT.toSet_lrRationalPolytope`.
-/

public section

open Finset
open scoped Pointwise

namespace SkewGT

variable {m r : ℕ}

/-! ### The Littlewood–Richardson polytope is a rational polytope -/

/-- The index type of the inequalities defining the Littlewood–Richardson polytope: the two
interlacing conditions, the lattice conditions, and the equalities for the content, the bottom
row and the top row (each equality as two inequalities, indexed by a sign). -/
abbrev LRIneq (m r : ℕ) : Type :=
  (Fin m × Fin r ⊕ Fin m × Fin r × Fin r) ⊕ (Fin m × Fin m × Fin r) ⊕
    (Bool × Fin m ⊕ Bool × Fin r ⊕ Bool × Fin r)

/-- The sign attached to `s : Bool`. -/
def lrSign (s : Bool) : ℤ := if s then 1 else -1

/-- The integral vector of the linear form `x ↦ x (i + 1, j) - x (i, j)` (`SkewGT.rowCount`). -/
@[expose]
def rowCountVec (i : Fin m) (j : Fin r) : Fin (m + 1) × Fin r → ℤ :=
  Pi.single (i.succ, j) 1 - Pi.single (i.castSucc, j) 1

/-- The normals of the inequalities defining the Littlewood–Richardson polytope. -/
@[expose]
def lrRow : LRIneq m r → Fin (m + 1) × Fin r → ℤ
  | .inl (.inl (i, j)) => Pi.single (i.castSucc, j) 1 - Pi.single (i.succ, j) 1
  | .inl (.inr (i, j, j')) =>
    if (j' : ℕ) = j + 1 then Pi.single (i.succ, j') 1 - Pi.single (i.castSucc, j) 1 else 0
  | .inr (.inl (i, i', t)) =>
    if (i' : ℕ) = i + 1 then ∑ j ∈ Iic t, rowCountVec i' j - ∑ j ∈ Iio t, rowCountVec i j
    else 0
  | .inr (.inr (.inl (s, i))) => lrSign s • ∑ j, rowCountVec i j
  | .inr (.inr (.inr (.inl (s, j)))) => lrSign s • Pi.single (0, j) 1
  | .inr (.inr (.inr (.inr (s, j)))) => lrSign s • Pi.single (Fin.last m, j) 1

/-- The right-hand sides of the inequalities defining the Littlewood–Richardson polytope of
skew shape `outer / inner` and content `μ`. -/
@[expose]
def lrBound (outer inner : Fin r → ℤ) (μ : Fin m → ℤ) : LRIneq m r → ℤ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (s, i))) => lrSign s * μ i
  | .inr (.inr (.inr (.inl (s, j)))) => lrSign s * inner j
  | .inr (.inr (.inr (.inr (s, j)))) => lrSign s * outer j

private theorem lrSign_iff (u c : ℚ) :
    (∀ s : Bool, (lrSign s : ℚ) * u ≤ (lrSign s : ℚ) * c) ↔ u = c := by
  simp only [Bool.forall_bool, lrSign]
  constructor
  · grind
  · simp_all

/-- The row-count functional evaluates to the row count. -/
theorem linForm_rowCountVec (x : Fin (m + 1) × Fin r → ℚ) (i : Fin m) (j : Fin r) :
    RationalPolytope.linForm x (rowCountVec i j) = rowCount x i j := by
  simp [rowCountVec, rowCount, map_sub, RationalPolytope.linForm_single]

/-- Membership in the Littlewood–Richardson polytope through its inequalities. -/
theorem mem_lrPolytope_iff_ineq {outer inner : Fin r → ℤ} {μ : Fin m → ℤ}
    {x : Fin (m + 1) × Fin r → ℚ} :
    x ∈ lrPolytope (fun j => (outer j : ℚ)) (fun j => (inner j : ℚ)) (fun i => (μ i : ℚ)) ↔
      ∀ c, RationalPolytope.linForm x (lrRow c) ≤ lrBound outer inner μ c := by
  have hle (i j) : RationalPolytope.linForm x (lrRow (.inl (.inl (i, j)))) ≤
      lrBound outer inner μ (.inl (.inl (i, j))) ↔ x (i.castSucc, j) ≤ x (i.succ, j) := by
    simp only [lrRow, lrBound, map_sub, RationalPolytope.linForm_single, Int.cast_zero,
      sub_nonpos]
  have hsucc (i j j') : RationalPolytope.linForm x (lrRow (.inl (.inr (i, j, j')))) ≤
      lrBound outer inner μ (.inl (.inr (i, j, j'))) ↔
        ((j' : ℕ) = j + 1 → x (i.succ, j') ≤ x (i.castSucc, j)) := by
    simp only [lrRow, lrBound, Int.cast_zero]
    split_ifs with h
    · simp only [map_sub, RationalPolytope.linForm_single, sub_nonpos, h, forall_const]
    · simp only [map_zero, le_refl, h, false_implies]
  have hlat (i i' t) : RationalPolytope.linForm x (lrRow (.inr (.inl (i, i', t)))) ≤
      lrBound outer inner μ (.inr (.inl (i, i', t))) ↔
        ((i' : ℕ) = i + 1 → ∑ j ∈ Iic t, rowCount x i' j ≤ ∑ j ∈ Iio t, rowCount x i j) := by
    simp only [lrRow, lrBound, Int.cast_zero]
    split_ifs with h
    · simp only [map_sub, map_sum, linForm_rowCountVec, sub_nonpos, h, forall_const]
    · simp only [map_zero, le_refl, h, false_implies]
  have hcont (i) : (∀ s, RationalPolytope.linForm x (lrRow (.inr (.inr (.inl (s, i))))) ≤
      lrBound outer inner μ (.inr (.inr (.inl (s, i))))) ↔ content x i = μ i := by
    rw [← lrSign_iff]
    simp only [lrRow, lrBound, map_zsmul, map_sum, linForm_rowCountVec]
    simp only [zsmul_eq_mul, Int.cast_mul, content, rowCount]
  have hzero (j) : (∀ s, RationalPolytope.linForm x (lrRow (.inr (.inr (.inr (.inl (s, j)))))) ≤
      lrBound outer inner μ (.inr (.inr (.inr (.inl (s, j)))))) ↔ x (0, j) = inner j := by
    rw [← lrSign_iff]
    simp only [lrRow, lrBound, map_zsmul]
    simp only [RationalPolytope.linForm_single, zsmul_eq_mul, Int.cast_mul]
  have hlast (j) : (∀ s, RationalPolytope.linForm x
      (lrRow (.inr (.inr (.inr (.inr (s, j)))))) ≤
      lrBound outer inner μ (.inr (.inr (.inr (.inr (s, j)))))) ↔
        x (Fin.last m, j) = outer j := by
    rw [← lrSign_iff]
    simp only [lrRow, lrBound, map_zsmul]
    simp only [RationalPolytope.linForm_single, zsmul_eq_mul, Int.cast_mul]
  rw [mem_lrPolytope]
  constructor
  · rintro ⟨hp, hc, hL⟩ c
    rcases c with (⟨i, j⟩ | ⟨i, j, j'⟩) | ⟨i, i', t⟩ | ⟨s, i⟩ | ⟨s, j⟩ | ⟨s, j⟩
    · exact (hle i j).2 (hp.le_succ i j)
    · exact (hsucc i j j').2 (hp.succ_le i j j')
    · exact (hlat i i' t).2 fun h => hL i i' h t
    · exact (hcont i).2 (congrFun hc i) s
    · exact (hzero j).2 (hp.zero_level j) s
    · exact (hlast j).2 (hp.last_level j) s
  · intro hx
    exact ⟨⟨fun j => (hzero j).1 fun s => hx _, fun j => (hlast j).1 fun s => hx _,
      fun i j => (hle i j).1 (hx _), fun i j j' => (hsucc i j j').1 (hx _)⟩,
      funext fun i => (hcont i).1 fun s => hx _, fun i i' h t => (hlat i i' t).1 (hx _) h⟩

/-- The **Littlewood–Richardson polytope** `SkewGT.lrPolytope` of integral data (skew shape
`outer / inner`, content `μ`) as a rational polytope. It is bounded because every entry of a
pattern lies between the bottom and the top row. -/
@[expose]
noncomputable def lrRationalPolytope (outer inner : Fin r → ℤ) (μ : Fin m → ℤ) :
    RationalPolytope (Fin (m + 1) × Fin r) :=
  RationalPolytope.ofFintype lrRow (lrBound outer inner μ)
    ⟨∑ j, (|(inner j : ℚ)| + |(outer j : ℚ)|), fun x hx γ => by
      have hp := (mem_lrPolytope_iff_ineq.2 hx).1
      have h₁ := hp.zero_le γ.1 γ.2
      have h₂ := hp.le_last γ.1 γ.2
      have h : |x γ| ≤ |(inner γ.2 : ℚ)| + |(outer γ.2 : ℚ)| := by
        refine abs_le.2 ⟨?_, ?_⟩
        · linarith [neg_abs_le (inner γ.2 : ℚ), abs_nonneg (outer γ.2 : ℚ)]
        · linarith [le_abs_self (outer γ.2 : ℚ), abs_nonneg (inner γ.2 : ℚ)]
      exact h.trans (Finset.single_le_sum (f := fun j => |(inner j : ℚ)| + |(outer j : ℚ)|)
        (fun _ _ => by positivity) (Finset.mem_univ γ.2))⟩

/-- The points of `SkewGT.lrRationalPolytope` are those of `SkewGT.lrPolytope`. -/
theorem toSet_lrRationalPolytope (outer inner : Fin r → ℤ) (μ : Fin m → ℤ) :
    (lrRationalPolytope outer inner μ).toSet =
      lrPolytope (fun j => (outer j : ℚ)) (fun j => (inner j : ℚ)) (fun i => (μ i : ℚ)) := by
  ext x
  rw [lrRationalPolytope, RationalPolytope.mem_toSet_ofFintype, mem_lrPolytope_iff_ineq]
  rfl

end SkewGT
