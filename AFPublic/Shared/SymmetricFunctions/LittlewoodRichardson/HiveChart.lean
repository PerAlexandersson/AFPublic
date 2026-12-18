/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveDefs
public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.GelfandTsetlin.Stretch
import AFPublic.Shared.Combinatorics.TriangularGrid.Basic

/-!
# The hive chart for Littlewood–Richardson patterns

Hive heights are row prefix sums. The inverse takes horizontal differences, with
zero boundary required for variations.

## Main declarations

* `SkewGT.hiveHeight`, `SkewGT.ofHive`: the two coordinate maps.
* `SkewGT.frozen_of_mem_lrPolytope`, `SkewGT.frozen_of_mem_vectorSpan`.
* `SkewGT.isHive_hiveHeight`, `SkewGT.hiveHeight_zero_boundary`.
* `SkewGT.ofHive_hiveHeight`, `SkewGT.hiveHeight_ofHive`, `SkewGT.isLRStep_ofHive`.
* `SkewGT.slack_hiveHeight_eq_zero_of_flat`: flatness at a generic point.
* `SkewGT.ofHive_mem_vectorSpan`: the tangent bridge, conditional on WP1.
-/

public section

namespace SkewGT

open Finset

variable {r : ℕ}

private theorem chart_mod_one_add : (1 : ZMod 6) + 1 = 2 := by decide
private theorem chart_mod_two_add : (2 : ZMod 6) + 1 = 3 := by decide
private theorem chart_mod_two_sub : (2 : ZMod 6) - 1 = 1 := by decide

attribute [local simp] chart_mod_one_add chart_mod_two_add chart_mod_two_sub

/-- A row prefix sum, allowing an integer upper endpoint. -/
@[expose]
def hivePrefix {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i : Fin (r + 1)) (j : ℤ) : R :=
  ∑ t ∈ univ.filter (fun t : Fin r => (t : ℤ) < j), x (i, t)

/-- Row prefix sums on the hive triangle, extended by zero. -/
@[expose]
def hiveHeight {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (v : TriGrid.Vtx) : R := by
  letI : Decidable (v ∈ TriGrid.Tri r) := by
    change Decidable (0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ (r : ℤ))
    infer_instance
  exact if h : v ∈ TriGrid.Tri r then
    hivePrefix x ⟨v.1.toNat, by
      obtain ⟨_, _, _⟩ := h
      lia⟩ v.2
  else 0

/-- Horizontal differences of a height function. -/
@[expose]
def ofHive {R : Type*} [AddCommGroup R] (d : TriGrid.Vtx → R) :
    Fin (r + 1) × Fin r → R :=
  fun γ => d (γ.1, (γ.2 : ℤ) + 1) - d (γ.1, γ.2)

/-- Evaluation of the chart at an indexed vertex of the triangle. -/
theorem hiveHeight_apply {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i : Fin (r + 1)) (j : ℤ)
    (hij : (i : ℤ) ≤ j) (hjr : j ≤ r) :
    hiveHeight x (i, j) = hivePrefix x i j := by
  have hv : ((i : ℤ), j) ∈ TriGrid.Tri r := ⟨by positivity, hij, hjr⟩
  simp [hiveHeight, hv]

/-- Prefix sums gain one coordinate at each horizontal edge. -/
theorem hivePrefix_succ {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i : Fin (r + 1)) (j : Fin r) :
    hivePrefix x i ((j : ℤ) + 1) = hivePrefix x i j + x (i, j) := by
  have hs : univ.filter (fun t : Fin r => (t : ℤ) < (j : ℤ) + 1) =
      insert j (univ.filter (fun t : Fin r => (t : ℤ) < (j : ℤ))) := by
    grind
  have hj : j ∉ univ.filter (fun t : Fin r => (t : ℤ) < (j : ℤ)) := by simp
  simp only [hivePrefix, hs, sum_insert hj]
  abel

/-- Lattice patterns contain no letter strictly greater than its row index. -/
theorem rowCount_eq_zero_of_lt {outer inner μ : Fin r → ℚ}
    {x : Fin (r + 1) × Fin r → ℚ} (hx : x ∈ lrPolytope outer inner μ)
    (i j : Fin r) (hji : j < i) : rowCount x i j = 0 := by
  have hn (a b : Fin r) : 0 ≤ rowCount x a b := sub_nonneg.2 (hx.1.le_succ a b)
  have main : ∀ n (hi : n < r), ∀ j : Fin r, j.val < n →
      rowCount x ⟨n, hi⟩ j = 0 := by
    intro n
    induction n with
    | zero => intro _ j h; lia
    | succ n ih =>
      intro hi j hj
      let a : Fin r := ⟨n, by lia⟩
      have hz : ∑ t ∈ Iio j, rowCount x a t = 0 :=
        sum_eq_zero fun t ht ↦ ih a.isLt t (by have := Fin.lt_def.1 (mem_Iio.1 ht); lia)
      have hlat := hx.2.2 a ⟨n + 1, hi⟩ rfl j
      rw [hz] at hlat
      exact le_antisymm
        ((single_le_sum (fun t _ ↦ hn _ t) (mem_Iic.2 le_rfl)).trans hlat) (hn _ j)
  exact main i.val i.isLt j hji

/-- The levels strictly below the diagonal are fixed by the outer boundary. -/
theorem frozen_of_mem_lrPolytope {outer inner μ : Fin r → ℚ}
    {x : Fin (r + 1) × Fin r → ℚ} (hx : x ∈ lrPolytope outer inner μ)
    (i : Fin (r + 1)) (j : Fin r) (hji : j.val < i.val) : x (i, j) = outer j := by
  have main : ∀ i : Fin (r + 1), j.val < i.val → x (i, j) = outer j := by
    apply Fin.reverseInduction
    · intro _
      exact hx.1.last_level j
    · intro a ih hja
      have hz := rowCount_eq_zero_of_lt hx a j hja
      have he := ih (by simpa only [Fin.val_succ, Fin.val_castSucc] using
        Nat.lt_succ_of_lt hja)
      unfold rowCount at hz
      linarith
  exact main i hji

/-- The row prefix at zero is empty. -/
theorem hivePrefix_zero {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i : Fin (r + 1)) : hivePrefix x i 0 = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  have := (mem_filter.1 hj).2
  lia

/-- At the final column, the prefix is the whole row. -/
theorem hivePrefix_last {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i : Fin (r + 1)) :
    hivePrefix x i r = ∑ j, x (i, j) := by
  simp [hivePrefix]

private theorem chart_linear_eq_zero {M : Type*} {s : Set (M → ℚ)}
    (f : (M → ℚ) →ₗ[ℚ] ℚ) {b : ℚ} (hf : ∀ x ∈ s, f x = b)
    {c : M → ℚ} (hc : c ∈ vectorSpan ℚ s) : f c = 0 := by
  have hspan : vectorSpan ℚ s ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0
    rw [map_sub, hf x hx, hf y hy, sub_self]
  exact hspan hc

/-- Frozen coordinates, boundary levels and content vanish on the direction space. -/
theorem frozen_of_mem_vectorSpan {outer inner μ : Fin r → ℤ}
    {c : Fin (r + 1) × Fin r → ℚ}
    (hc : c ∈ vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet) :
    (∀ (i : Fin (r + 1)) (j : Fin r), j.val < i.val → c (i, j) = 0) ∧
      (∀ j, c (0, j) = 0) ∧ (∀ j, c (Fin.last r, j) = 0) ∧ content c = 0 := by
  have heval (i : Fin (r + 1)) (j : Fin r) (b : ℚ)
      (he : ∀ x ∈ (lrRationalPolytope outer inner μ).toSet, x (i, j) = b) : c (i, j) = 0 :=
    chart_linear_eq_zero
      { toFun := fun x => x (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } he hc
  have hmem := (toSet_lrRationalPolytope outer inner μ).subset
  refine ⟨fun i j hji ↦ heval i j (outer j) fun x hx ↦
      frozen_of_mem_lrPolytope (hmem hx) i j hji,
    fun j ↦ heval 0 j (inner j) fun x hx ↦ (hmem hx).1.zero_level j,
    fun j ↦ heval (Fin.last r) j (outer j) fun x hx ↦ (hmem hx).1.last_level j, ?_⟩
  · funext i
    apply chart_linear_eq_zero (b := (μ i : ℚ))
      { toFun := fun x => content x i
        map_add' := fun x y => congrFun (content_add x y) i
        map_smul' := fun a x => congrFun (content_smul x a) i } _ hc
    intro x hx
    exact congrFun (hmem hx).2.1 i

/-- Zero content and zero initial level imply zero sums at every level. -/
theorem sum_level_eq_zero {R : Type*} [AddCommGroup R]
    {c : Fin (r + 1) × Fin r → R} (h0 : ∀ j, c (0, j) = 0) (hc : content c = 0)
    (i : Fin (r + 1)) : ∑ j, c (i, j) = 0 := by
  induction i using Fin.induction with
  | zero => simp [h0]
  | succ a ih =>
    have he := congrFun hc a
    simp only [content, Pi.zero_apply, sum_sub_distrib] at he
    rw [ih, sub_zero] at he
    exact he

/-- Homogeneous boundary and frozen-coordinate conditions give zero boundary heights. -/
theorem hiveHeight_zero_boundary_of_eq {R : Type*} [AddCommGroup R]
    {c : Fin (r + 1) × Fin r → R}
    (hf : ∀ (i : Fin (r + 1)) (j : Fin r), j.val < i.val → c (i, j) = 0)
    (h0 : ∀ j, c (0, j) = 0) (hc : content c = 0) :
    ∀ v, v ∉ TriGrid.Inner r → hiveHeight c v = 0 := by
  intro v hv
  by_cases ht : v ∈ TriGrid.Tri r
  · let i : Fin (r + 1) := ⟨v.1.toNat, by
      obtain ⟨_, _, _⟩ := ht
      lia⟩
    have hi : (i : ℤ) = v.1 := Int.toNat_of_nonneg ht.1
    have he : hiveHeight c v = hivePrefix c i v.2 := by
      rw [hiveHeight, dite_eq_left ht]
    rw [he]
    have hb : v.1 = 0 ∨ v.1 = v.2 ∨ v.2 = r := by
      simp only [TriGrid.Inner, Set.mem_ofPred_eq, not_and, not_lt] at hv
      obtain ⟨_, _, _⟩ := ht
      lia
    rcases hb with hb | hb | hb
    · have hz : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; lia)
      simp [hivePrefix, hz, h0]
    · apply sum_eq_zero
      intro j hj
      apply hf i j
      have := (mem_filter.1 hj).2
      lia
    · rw [hb, hivePrefix_last]
      exact sum_level_eq_zero h0 hc i
  · simp only [hiveHeight, dite_eq_right ht]

/-- The chart maps integral direction vectors to zero-boundary heights. -/
theorem hiveHeight_zero_boundary {outer inner μ : Fin r → ℤ}
    {c : Fin (r + 1) × Fin r → ℤ}
    (hc : (fun γ => (c γ : ℚ)) ∈
      vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet) :
    ∀ v, v ∉ TriGrid.Inner r → hiveHeight c v = 0 := by
  obtain ⟨hf, h0, _, hcont⟩ := frozen_of_mem_vectorSpan hc
  refine hiveHeight_zero_boundary_of_eq (fun i j hji ↦ by exact_mod_cast hf i j hji)
    (fun j ↦ by exact_mod_cast h0 j) ?_
  ext i
  have he := congrFun hcont i
  simp only [content, Pi.zero_apply] at he ⊢
  exact_mod_cast he

/-- Horizontal differences recover arrays with zero frozen coordinates. -/
theorem ofHive_hiveHeight {R : Type*} [AddCommGroup R]
    {c : Fin (r + 1) × Fin r → R}
    (hf : ∀ (i : Fin (r + 1)) (j : Fin r), j.val < i.val → c (i, j) = 0) :
    ofHive (hiveHeight c) = c := by
  funext γ
  rcases γ with ⟨i, j⟩
  unfold ofHive
  by_cases hij : i.val ≤ j.val
  · rw [hiveHeight_apply c i ((j : ℤ) + 1) (by lia) (by have := j.isLt; lia),
      hiveHeight_apply c i (j : ℤ) (by exact_mod_cast hij) (by exact_mod_cast j.isLt.le),
      hivePrefix_succ]
    abel
  · have hc : c (i, j) = 0 := hf i j (by lia)
    -- Below the diagonal both prefixes are empty or sums of frozen coordinates.
    have hz (t : ℤ) (ht : t ≤ i) : hiveHeight c ((i : ℤ), t) = 0 := by
      unfold hiveHeight
      split
      · apply sum_eq_zero
        intro a ha
        apply hf
        have ha' := (mem_filter.1 ha).2
        simp only [Int.toNat_natCast]
        exact_mod_cast (show (a : ℤ) < (i : ℤ) by lia)
      · rfl
    rw [hz _ (by exact_mod_cast (show j.val + 1 ≤ i.val by lia)),
      hz _ (by exact_mod_cast (show j.val ≤ i.val by lia)), sub_self, hc]

/-- Prefix sums of horizontal differences telescope. -/
theorem hivePrefix_ofHive {R : Type*} [AddCommGroup R] (d : TriGrid.Vtx → R)
    (i : Fin (r + 1)) (t : ℕ) (ht : t ≤ r) :
    hivePrefix (ofHive (r := r) d) i t = d (i, t) - d (i, 0) := by
  induction t with
  | zero => simp [hivePrefix_zero]
  | succ t ih =>
    let j : Fin r := ⟨t, by lia⟩
    have he := hivePrefix_succ (ofHive (r := r) d) i j
    change hivePrefix (ofHive (r := r) d) i ((t : ℤ) + 1) = _
    rw [he, ih (by lia)]
    dsimp [ofHive, j]
    abel

/-- The chart recovers any zero-boundary height function. -/
theorem hiveHeight_ofHive {R : Type*} [AddCommGroup R] {d : TriGrid.Vtx → R}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0) :
    hiveHeight (ofHive (r := r) d) = d := by
  funext v
  by_cases ht : v ∈ TriGrid.Tri r
  · let i : Fin (r + 1) := ⟨v.1.toNat, by
      obtain ⟨_, _, _⟩ := ht
      lia⟩
    have hi : (i : ℤ) = v.1 := Int.toNat_of_nonneg ht.1
    have hj : (v.2.toNat : ℤ) = v.2 := Int.toNat_of_nonneg (ht.1.trans ht.2.1)
    have hjr : v.2.toNat ≤ r := by have := ht.2.2; lia
    have he := hiveHeight_apply (ofHive (r := r) d) i v.2 (by simpa only [hi] using ht.2.1)
      ht.2.2
    rw [show v = ((i : ℤ), v.2) by ext <;> simp [hi], he, ← hj,
      hivePrefix_ofHive d i _ hjr]
    rw [h0 ((i : ℤ), 0) (by simp [TriGrid.Inner]), sub_zero]
  · have hn : v ∉ TriGrid.Inner r := by
      intro hv
      exact ht ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
    simp [hiveHeight, ht, h0 v hn]

/-- The diagonal prefix difference is the height change on a unit diagonal edge. -/
theorem diagDiff_ofHive {d : TriGrid.Vtx → ℤ}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0) (a t : Fin r) :
    diagDiff (ofHive (r := r) d) a t =
      d ((a : ℤ) + 1, (t : ℤ) + 1) - d (a, t) := by
  have hs : ∑ j ∈ Iic t, ofHive d (a.succ, j) =
      hivePrefix (ofHive (r := r) d) a.succ ((t : ℤ) + 1) := by
    congr 1
    ext j
    simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def]
    lia
  have hs' : ∑ j ∈ Iio t, ofHive d (a.castSucc, j) =
      hivePrefix (ofHive (r := r) d) a.castSucc t := by
    congr 1
    ext j
    simp only [mem_Iio, mem_filter, mem_univ, true_and, Fin.lt_def]
    lia
  rw [diagDiff, hs, hs']
  have he := hivePrefix_ofHive d a.succ (t.val + 1) (by have := t.isLt; lia)
  have he' := hivePrefix_ofHive d a.castSucc t.val t.isLt.le
  simp only [Nat.cast_add, Nat.cast_one] at he
  have hz (q : ℤ) : d (q, 0) = 0 := by
    apply h0
    simp only [TriGrid.Inner, Set.mem_ofPred_eq]
    lia
  rw [he, he', hz, hz]
  simp

/-- Unit edge differences give an LR move for a zero-boundary height function. -/
theorem isLRStep_ofHive {d : TriGrid.Vtx → ℤ}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0)
    (h : ∀ p k, |d (p + TriGrid.u k) - d p| ≤ 1) :
    IsLRStep (ofHive (r := r) d) := by
  constructor
  · rintro ⟨i, j⟩
    simpa [ofHive, TriGrid.u] using h ((i : ℤ), (j : ℤ)) 0
  · intro a t
    rw [diagDiff_ofHive h0]
    simpa [TriGrid.u] using h ((a : ℤ), (t : ℤ)) 1

/-- The chart commutes with subtraction. -/
theorem hiveHeight_sub {R : Type*} [AddCommGroup R]
    (c d : Fin (r + 1) × Fin r → R) :
    hiveHeight (c - d) = hiveHeight c - hiveHeight d := by
  funext v
  by_cases hv : v ∈ TriGrid.Tri r
  · simp [hiveHeight, hv, hivePrefix, sum_sub_distrib]
  · simp [hiveHeight, hv]

/-- The edge norm of a difference can be computed before or after taking the chart. -/
theorem edgeNorm_hiveHeight_sub (c d : Fin (r + 1) × Fin r → ℤ) :
    TriGrid.edgeNorm (hiveHeight (c - d)) =
      TriGrid.edgeNorm (hiveHeight c - hiveHeight d) := by
  rw [hiveHeight_sub]

/-- The diagonal rhombus records the first interlacing inequality. -/
theorem slack_hiveHeight_one {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i j : Fin r) (hij : i < j) :
    TriGrid.slack (hiveHeight x) (i, j) 1 = x (i.succ, j) - x (i.castSucc, j) := by
  have h₃ : (j : ℤ) + 1 ≤ (r : ℤ) := by have := j.isLt; lia
  have hc : (i.castSucc : ℤ) = i := rfl
  norm_num [TriGrid.slack, TriGrid.u]
  change hiveHeight x ((i.castSucc : ℤ), j) +
      hiveHeight x ((i.succ : ℤ), (j : ℤ) + 1) -
      hiveHeight x ((i.succ : ℤ), j) -
      hiveHeight x ((i.castSucc : ℤ), (j : ℤ) + 1) = _
  rw [hiveHeight_apply x i.castSucc (j : ℤ) (by lia) (by lia),
    hiveHeight_apply x i.succ ((j : ℤ) + 1) (by lia) h₃,
    hiveHeight_apply x i.succ (j : ℤ) (by lia) (by lia),
    hiveHeight_apply x i.castSucc ((j : ℤ) + 1) (by lia) h₃,
    hivePrefix_succ, hivePrefix_succ]
  abel

/-- The vertical rhombus records the second interlacing inequality. -/
theorem slack_hiveHeight_two {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R) (i j j' : Fin r)
    (hij : i.val ≤ j.val) (hjj' : j'.val = j.val + 1) :
    TriGrid.slack (hiveHeight x) ((i : ℤ), (j : ℤ) + 1) 2 =
      x (i.castSucc, j) - x (i.succ, j') := by
  have hc : (i.castSucc : ℤ) = i := rfl
  have hjr : (j' : ℤ) + 1 ≤ (r : ℤ) := by have := j'.isLt; lia
  have hje : (j : ℤ) + 1 = (j' : ℤ) := by exact_mod_cast hjj'.symm
  norm_num [TriGrid.slack, TriGrid.u]
  change hiveHeight x ((i.castSucc : ℤ), (j : ℤ) + 1) +
      hiveHeight x ((i.succ : ℤ), (j : ℤ) + 1) -
      hiveHeight x ((i.castSucc : ℤ), (j : ℤ)) -
      hiveHeight x ((i.succ : ℤ), ((j : ℤ) + 1) + 1) = _
  rw [hiveHeight_apply x i.castSucc ((j : ℤ) + 1) (by lia) (by lia),
    hiveHeight_apply x i.succ ((j : ℤ) + 1) (by lia) (by lia),
    hiveHeight_apply x i.castSucc (j : ℤ) (by lia) (by lia),
    hiveHeight_apply x i.succ (((j : ℤ) + 1) + 1) (by lia) (by lia),
    hivePrefix_succ]
  rw [hje, hivePrefix_succ]
  abel

/-- The horizontal rhombus records the lattice inequality. -/
theorem slack_hiveHeight_zero {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R)
    (i i' t : Fin r) (hii' : i'.val = i.val + 1) (hit : i.val < t.val) :
    TriGrid.slack (hiveHeight x) ((i : ℤ) + 1, (t : ℤ)) 0 =
      (∑ j ∈ Iio t, rowCount x i j) - ∑ j ∈ Iic t, rowCount x i' j := by
  have hie : i'.castSucc = i.succ := Fin.ext hii'
  have hc : (i.castSucc : ℤ) = i := rfl
  have htr : (t : ℤ) + 1 ≤ (r : ℤ) := by have := t.isLt; lia
  have hi' : (i : ℤ) + 1 = (i' : ℤ) := by exact_mod_cast hii'.symm
  norm_num [TriGrid.slack, TriGrid.u]
  rw [hi']
  change hiveHeight x ((i'.castSucc : ℤ), t) +
      hiveHeight x ((i'.castSucc : ℤ), (t : ℤ) + 1) -
      hiveHeight x ((i'.succ : ℤ), (t : ℤ) + 1) -
      hiveHeight x ((i.castSucc : ℤ), t) = _
  rw [hie]
  rw [hiveHeight_apply x i.succ (t : ℤ) (by lia) (by lia),
    hiveHeight_apply x i.succ ((t : ℤ) + 1) (by lia) htr,
    hiveHeight_apply x i'.succ ((t : ℤ) + 1) (by lia) htr,
    hiveHeight_apply x i.castSucc (t : ℤ) (by lia) (by lia)]
  have hic : univ.filter (fun j : Fin r => (j : ℤ) < (t : ℤ) + 1) = Iic t := by
    grind
  have hio : univ.filter (fun j : Fin r => (j : ℤ) < (t : ℤ)) = Iio t := by
    grind
  simp only [hivePrefix, hic, hio, rowCount, sum_sub_distrib, hie]
  abel

private theorem chart_row_three (outer inner μ : Fin r → ℤ)
    (p : TriGrid.Vtx) (k : ZMod 6) (hk : k = 0 ∨ k = 1 ∨ k = 2) (hp : TriGrid.RhombIn r p k) :
    ∃ row : LRIneq r r, lrBound outer inner μ row = 0 ∧
      ∀ y : Fin (r + 1) × Fin r → ℚ,
        TriGrid.slack (hiveHeight y) p k = -RationalPolytope.linForm y (lrRow row) := by
  rcases p with ⟨a, b⟩
  rcases hk with rfl | rfl | rfl
  · have hb : 1 ≤ a ∧ a ≤ b ∧ b < r := by
      simp [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u] at hp
      lia
    let i : Fin r := ⟨(a - 1).toNat, by lia⟩
    let i' : Fin r := ⟨a.toNat, by lia⟩
    let t : Fin r := ⟨b.toNat, by lia⟩
    have he : i'.val = i.val + 1 := by dsimp [i, i']; lia
    have hit : i.val < t.val := by dsimp [i, t]; lia
    have hi : (i : ℤ) + 1 = a := by dsimp [i]; lia
    have ht : (t : ℤ) = b := by dsimp [t]; lia
    refine ⟨.inr (.inl (i, i', t)), rfl, ?_⟩
    intro y
    have hs := slack_hiveHeight_zero y i i' t he hit
    rw [hi, ht] at hs
    rw [hs]
    simp only [lrRow, ite_eq_left he, map_sub, map_sum, linForm_rowCountVec]
    ring
  · have hb : 0 ≤ a ∧ a < b ∧ b < r := by
      simp [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u] at hp
      lia
    let i : Fin r := ⟨a.toNat, by lia⟩
    let j : Fin r := ⟨b.toNat, by lia⟩
    have hi : (i : ℤ) = a := by dsimp [i]; lia
    have hj : (j : ℤ) = b := by dsimp [j]; lia
    refine ⟨.inl (.inl (i, j)), rfl, ?_⟩
    intro y
    have hs := slack_hiveHeight_one y i j (by change a.toNat < b.toNat; lia)
    rw [hi, hj] at hs
    rw [hs]
    simp only [lrRow, map_sub, RationalPolytope.linForm_single]
    ring
  · have hb : 0 ≤ a ∧ a < b ∧ b < r := by
      simp [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u] at hp
      lia
    let i : Fin r := ⟨a.toNat, by lia⟩
    let j : Fin r := ⟨(b - 1).toNat, by lia⟩
    let j' : Fin r := ⟨b.toNat, by lia⟩
    have he : j'.val = j.val + 1 := by dsimp [j, j']; lia
    have hij : i.val ≤ j.val := by dsimp [i, j]; lia
    have hi : (i : ℤ) = a := by dsimp [i]; lia
    have hj : (j : ℤ) + 1 = b := by dsimp [j]; lia
    refine ⟨.inl (.inr (i, j, j')), rfl, ?_⟩
    intro y
    have hs := slack_hiveHeight_two y i j j' hij he
    rw [hi, hj] at hs
    rw [hs]
    simp only [lrRow, ite_eq_left he, map_sub, RationalPolytope.linForm_single]
    ring

private theorem chart_row (outer inner μ : Fin r → ℤ)
    (p : TriGrid.Vtx) (k : ZMod 6) (hp : TriGrid.RhombIn r p k) :
    ∃ row : LRIneq r r, lrBound outer inner μ row = 0 ∧
      ∀ y : Fin (r + 1) × Fin r → ℚ,
        TriGrid.slack (hiveHeight y) p k = -RationalPolytope.linForm y (lrRow row) := by
  have hpos := chart_row_three outer inner μ
  rcases TriGrid.direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos p 0 (.inl rfl) hp
  · exact hpos p 1 (.inr (.inl rfl)) hp
  · exact hpos p 2 (.inr (.inr rfl)) hp
  · obtain ⟨row, hb, hr⟩ := hpos (p + TriGrid.u 3) 0 (.inl rfl) hp.swap
    exact ⟨row, hb, fun y => (TriGrid.slack_swap (hiveHeight y) p 3).symm.trans (hr y)⟩
  · obtain ⟨row, hb, hr⟩ := hpos (p + TriGrid.u 4) 1 (.inr (.inl rfl)) hp.swap
    exact ⟨row, hb, fun y => (TriGrid.slack_swap (hiveHeight y) p 4).symm.trans (hr y)⟩
  · obtain ⟨row, hb, hr⟩ := hpos (p + TriGrid.u 5) 2 (.inr (.inr rfl)) hp.swap
    exact ⟨row, hb, fun y => (TriGrid.slack_swap (hiveHeight y) p 5).symm.trans (hr y)⟩

/-- Rational LR points map to hives. -/
theorem isHive_hiveHeight {outer inner μ : Fin r → ℤ}
    {x : Fin (r + 1) × Fin r → ℚ}
    (hx : x ∈ lrPolytope (fun j => (outer j : ℚ))
      (fun j => (inner j : ℚ)) (fun j => (μ j : ℚ))) :
    TriGrid.IsHive r (hiveHeight x) := by
  intro p k hp
  obtain ⟨row, hb, hr⟩ := chart_row outer inner μ p k hp
  rw [hr]
  apply neg_nonneg.2
  have he := mem_lrPolytope_iff_ineq.1 hx row
  simpa only [hb, Int.cast_zero] using he

/-- Zero-boundary heights give zero entries below the diagonal. -/
theorem ofHive_frozen {R : Type*} [AddCommGroup R] {d : TriGrid.Vtx → R}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0)
    (i : Fin (r + 1)) (j : Fin r) (hji : j.val < i.val) : ofHive d (i, j) = 0 := by
  have h₁ : ((i : ℤ), (j : ℤ) + 1) ∉ TriGrid.Inner r := by
    simp only [TriGrid.Inner, Set.mem_ofPred_eq]
    lia
  have h₂ : ((i : ℤ), (j : ℤ)) ∉ TriGrid.Inner r := by
    simp only [TriGrid.Inner, Set.mem_ofPred_eq]
    lia
  simp only [ofHive, h0 _ h₁, h0 _ h₂, sub_self]

/-- The inverse chart has zero boundary levels and zero content. -/
theorem ofHive_boundary {R : Type*} [AddCommGroup R] {d : TriGrid.Vtx → R}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0) :
    (∀ j, ofHive (r := r) d (0, j) = 0) ∧
      (∀ j, ofHive (r := r) d (Fin.last r, j) = 0) ∧
      content (ofHive (r := r) d) = 0 := by
  have hsum (i : Fin (r + 1)) : ∑ j, ofHive d (i, j) = 0 := by
    rw [← hivePrefix_last, hivePrefix_ofHive d i r le_rfl]
    rw [h0 ((i : ℤ), (r : ℤ)) (by simp [TriGrid.Inner]),
      h0 ((i : ℤ), 0) (by simp [TriGrid.Inner]), sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp [ofHive, h0, TriGrid.Inner]
  · intro j
    have hl (t : ℤ) : d ((r : ℤ), t) = 0 := by
      apply h0
      simp only [TriGrid.Inner, Set.mem_ofPred_eq]
      lia
    simp [ofHive, hl]
  · funext i
    simp only [content, sum_sub_distrib, hsum, sub_self, Pi.zero_apply]

private theorem chart_rowCount_below {R : Type*} [AddCommGroup R]
    {c : Fin (r + 1) × Fin r → R}
    (hf : ∀ (i : Fin (r + 1)) (j : Fin r), j.val < i.val → c (i, j) = 0)
    (i j : Fin r) (hji : j < i) : rowCount c i j = 0 := by
  rw [rowCount, hf i.succ j (by have := hji; simp only [Fin.lt_def] at this; lia),
    hf i.castSucc j hji, sub_self]

private theorem chart_diagonal_slack {R : Type*} [AddCommGroup R]
    (x : Fin (r + 1) × Fin r → R)
    (hf : ∀ i j : Fin r, j < i → rowCount x i j = 0)
    (i i' : Fin r) (hii' : i'.val = i.val + 1) :
    TriGrid.slack (hiveHeight x) ((i : ℤ) + 1, (i : ℤ) + 1) 0 =
      rowCount x i i - rowCount x i' i' := by
  have hsum₁ : ∑ j ∈ Iio i', rowCount x i j = rowCount x i i :=
    sum_eq_single i
      (fun j hj hne ↦ hf i j (Fin.lt_def.2 (by
        have := Fin.lt_def.1 (mem_Iio.1 hj)
        have := Fin.val_ne_of_ne hne
        lia)))
      fun hn ↦ (hn (mem_Iio.2 (Fin.lt_def.2 (by lia)))).elim
  have hsum₂ : ∑ j ∈ Iic i', rowCount x i' j = rowCount x i' i' :=
    sum_eq_single i' (fun j hj hne ↦ hf i' j (lt_of_le_of_ne (mem_Iic.1 hj) hne))
      fun hn ↦ (hn (mem_Iic.2 le_rfl)).elim
  have hi' : (i : ℤ) + 1 = (i' : ℤ) := by exact_mod_cast hii'.symm
  have hs := slack_hiveHeight_zero x i i' i' hii' (by lia)
  rw [hsum₁, hsum₂] at hs
  simpa only [hi'] using hs

private theorem chart_rhomb_diagonal (i i' : Fin r) (hii' : i'.val = i.val + 1) :
    TriGrid.RhombIn r ((i : ℤ) + 1, (i : ℤ) + 1) 0 := by
  have := i.isLt
  have := i'.isLt
  norm_num [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u]
  lia

/-- The missing diagonal monotonicity inequality follows down a chain of lattice rhombi. -/
theorem rowCount_ofHive_nonneg_of_diagonal_tight {outer inner μ : Fin r → ℤ}
    {x : Fin (r + 1) × Fin r → ℚ}
    (hx : x ∈ (lrRationalPolytope outer inner μ).toSet) {d : TriGrid.Vtx → ℤ}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0)
    (hs : ∀ p k, TriGrid.Flat r (hiveHeight x) p k → 0 ≤ TriGrid.slack (R := ℤ) d p k)
    (i : Fin r) (hi : rowCount x i i = 0) : 0 ≤ rowCount (ofHive d) i i := by
  rw [toSet_lrRationalPolytope] at hx
  have hxzero := rowCount_eq_zero_of_lt hx
  have hdzero := chart_rowCount_below (ofHive_frozen h0)
  have hxnonneg (a : Fin r) : 0 ≤ rowCount x a a := sub_nonneg.2 (hx.1.le_succ a a)
  have hive := isHive_hiveHeight (outer := outer) (inner := inner) (μ := μ) hx
  have main : ∀ i : Fin r, rowCount x i i = 0 → 0 ≤ rowCount (ofHive d) i i := by
    cases r with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n =>
      apply Fin.reverseInduction
      · intro _
        simp [rowCount, ofHive, h0, TriGrid.Inner]
      · intro a ih ha
        let b : Fin (n + 1) := a.castSucc
        let b' : Fin (n + 1) := a.succ
        have he : b'.val = b.val + 1 := rfl
        have hr := chart_rhomb_diagonal b b' he
        have hslack := chart_diagonal_slack x hxzero b b' he
        have hh := hive _ _ hr
        rw [hslack] at hh
        have hb' : rowCount x b' b' = 0 := by
          grind
        have hflat : TriGrid.Flat (n + 1) (hiveHeight x)
            ((b : ℤ) + 1, (b : ℤ) + 1) 0 := ⟨hr, by rw [hslack, ha, hb', sub_self]⟩
        have hd := hs _ _ hflat
        have heq := chart_diagonal_slack (ofHive d) hdzero b b' he
        rw [hiveHeight_ofHive h0] at heq
        rw [heq] at hd
        have hnext := ih hb'
        linarith
  exact main i hi

/-- The rational hive chart is a linear map. -/
@[expose]
def hiveHeightLinear : (Fin (r + 1) × Fin r → ℚ) →ₗ[ℚ] (TriGrid.Vtx → ℚ) where
  toFun := hiveHeight
  map_add' x y := by
    funext v
    by_cases hv : v ∈ TriGrid.Tri r
    · simp [hiveHeight, hv, hivePrefix, sum_add_distrib]
    · simp [hiveHeight, hv]
  map_smul' a x := by
    funext v
    by_cases hv : v ∈ TriGrid.Tri r
    · simp [hiveHeight, hv, hivePrefix, mul_sum]
    · simp [hiveHeight, hv]

/-- The slack of a rhombus is a linear form in the pattern coordinates. -/
@[expose]
def hiveSlackLinear (p : TriGrid.Vtx) (k : ZMod 6) :
    (Fin (r + 1) × Fin r → ℚ) →ₗ[ℚ] ℚ where
  toFun x := TriGrid.slack (hiveHeight x) p k
  map_add' x y := by
    have he (v : TriGrid.Vtx) :
        hiveHeight (x + y) v = hiveHeight x v + hiveHeight y v :=
      congrFun ((hiveHeightLinear (r := r)).map_add x y) v
    simp only [TriGrid.slack, he]
    ring
  map_smul' a x := by
    have he (v : TriGrid.Vtx) : hiveHeight (a • x) v = a * hiveHeight x v :=
      congrFun ((hiveHeightLinear (r := r)).map_smul a x) v
    change TriGrid.slack (hiveHeight (a • x)) p k = a * TriGrid.slack (hiveHeight x) p k
    simp only [TriGrid.slack, he]
    ring

/-- Casting coefficients commutes with the hive chart. -/
theorem hiveHeight_intCast (c : Fin (r + 1) × Fin r → ℤ) (v : TriGrid.Vtx) :
    hiveHeight (fun γ => (c γ : ℚ)) v = (hiveHeight (R := ℤ) c v : ℚ) := by
  by_cases hv : v ∈ TriGrid.Tri r
  · simp [hiveHeight, hv, hivePrefix]
  · simp [hiveHeight, hv]

private theorem chart_rhomb_one (i j : Fin r) (hij : i < j) :
    TriGrid.RhombIn r ((i : ℤ), j) 1 := by
  have := i.isLt
  have := j.isLt
  norm_num [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u]
  lia

private theorem chart_rhomb_two (i j j' : Fin r) (hij : i.val ≤ j.val)
    (hjj' : j'.val = j.val + 1) :
    TriGrid.RhombIn r ((i : ℤ), (j : ℤ) + 1) 2 := by
  have := i.isLt
  have := j.isLt
  have := j'.isLt
  norm_num [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u]
  lia

private theorem chart_rhomb_zero (i i' t : Fin r) (hii' : i'.val = i.val + 1)
    (hit : i.val < t.val) : TriGrid.RhombIn r ((i : ℤ) + 1, (t : ℤ)) 0 := by
  have := i.isLt
  have := i'.isLt
  have := t.isLt
  norm_num [TriGrid.RhombIn, TriGrid.Tri, TriGrid.u]
  lia

/-- The non-rhombus diagonal rows are included in this rowwise tangent statement. -/
theorem ofHive_tangent_rows {outer inner μ : Fin r → ℤ}
    {x : Fin (r + 1) × Fin r → ℚ}
    (hx : x ∈ (lrRationalPolytope outer inner μ).toSet) {d : TriGrid.Vtx → ℤ}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → d v = 0)
    (hs : ∀ p k, TriGrid.Flat r (hiveHeight x) p k → 0 ≤ TriGrid.slack (R := ℤ) d p k)
    (k : LRIneq r r)
    (ht : RationalPolytope.linForm x (lrRow k) = lrBound outer inner μ k) :
    RationalPolytope.linForm
      (fun γ => (ofHive (R := ℤ) (r := r) d γ : ℚ)) (lrRow k) ≤ 0 := by
  let c : Fin (r + 1) × Fin r → ℚ := fun γ => (ofHive (R := ℤ) d γ : ℚ)
  have hc : hiveHeight c = fun v => (d v : ℚ) :=
    funext fun v ↦ by rw [hiveHeight_intCast, hiveHeight_ofHive h0]
  have hd (p : TriGrid.Vtx) (k : ZMod 6) (hf : TriGrid.Flat r (hiveHeight x) p k) :
      0 ≤ TriGrid.slack (hiveHeight c) p k := by
    rw [hc]
    have := hs p k hf
    simp only [TriGrid.slack]
    exact_mod_cast this
  have hcfrozen (i : Fin (r + 1)) (j : Fin r) (hji : j.val < i.val) : c (i, j) = 0 := by
    dsimp [c]
    rw [ofHive_frozen h0 i j hji, Int.cast_zero]
  have hcrow := chart_rowCount_below hcfrozen
  obtain ⟨hb0, hbr, hbcont⟩ := ofHive_boundary h0
  have hcont : content c = 0 := by
    ext i
    have he := congrFun hbcont i
    simp only [content, Pi.zero_apply] at he ⊢
    dsimp [c]
    exact_mod_cast he
  rcases k with (⟨i, j⟩ | ⟨i, j, j'⟩) |
    ⟨i, i', t⟩ | ⟨s, i⟩ | ⟨s, j⟩ | ⟨s, j⟩
  · simp only [lrRow, lrBound, map_sub, RationalPolytope.linForm_single,
      Int.cast_zero] at ht ⊢
    have ht' : rowCount x i j = 0 := by unfold rowCount; linarith
    have hn : 0 ≤ rowCount c i j := by
      by_cases hij : i < j
      · have hf : TriGrid.Flat r (hiveHeight x) ((i : ℤ), j) 1 :=
          ⟨chart_rhomb_one i j hij, by rw [slack_hiveHeight_one x i j hij]; exact ht'⟩
        have := hd _ _ hf
        rwa [slack_hiveHeight_one c i j hij] at this
      · by_cases he : i = j
        · subst j
          have hdiag := rowCount_ofHive_nonneg_of_diagonal_tight hx h0 hs i ht'
          dsimp [c, rowCount]
          exact_mod_cast hdiag
        · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm he)
          rw [hcrow i j hji]
    change c (i.castSucc, j) - c (i.succ, j) ≤ 0
    change 0 ≤ c (i.succ, j) - c (i.castSucc, j) at hn
    linarith
  · simp only [lrRow, lrBound, Int.cast_zero] at ht ⊢
    split_ifs with hjj'
    · simp only [ite_eq_left hjj', map_sub, RationalPolytope.linForm_single] at ht ⊢
      by_cases hij : i.val ≤ j.val
      · have hf : TriGrid.Flat r (hiveHeight x) ((i : ℤ), (j : ℤ) + 1) 2 :=
          ⟨chart_rhomb_two i j j' hij hjj', by
            rw [slack_hiveHeight_two x i j j' hij hjj']
            linarith⟩
        have := hd _ _ hf
        rw [slack_hiveHeight_two c i j j' hij hjj'] at this
        change c (i.succ, j') - c (i.castSucc, j) ≤ 0
        linarith
      · grind
    · simp
  · simp only [lrRow, lrBound, Int.cast_zero] at ht ⊢
    split_ifs with hii'
    · simp only [ite_eq_left hii', map_sub, map_sum, linForm_rowCountVec] at ht ⊢
      by_cases hit : i.val < t.val
      · have hf : TriGrid.Flat r (hiveHeight x) ((i : ℤ) + 1, (t : ℤ)) 0 :=
          ⟨chart_rhomb_zero i i' t hii' hit, by
            rw [slack_hiveHeight_zero x i i' t hii' hit]
            linarith⟩
        have := hd _ _ hf
        rw [slack_hiveHeight_zero c i i' t hii' hit] at this
        change (∑ j ∈ Iic t, rowCount c i' j) - ∑ j ∈ Iio t, rowCount c i j ≤ 0
        linarith
      · have hleft : ∑ j ∈ Iic t, rowCount c i' j = 0 :=
          sum_eq_zero fun j hj ↦ hcrow i' j
            (Fin.lt_def.2 (by have := Fin.le_def.1 (mem_Iic.1 hj); lia))
        have hright : ∑ j ∈ Iio t, rowCount c i j = 0 :=
          sum_eq_zero fun j hj ↦ hcrow i j
            (Fin.lt_def.2 (by have := Fin.lt_def.1 (mem_Iio.1 hj); lia))
        change (∑ j ∈ Iic t, rowCount c i' j) - ∑ j ∈ Iio t, rowCount c i j ≤ 0
        rw [hleft, hright, sub_self]
    · simp
  · simp only [lrRow, map_zsmul, map_sum, linForm_rowCountVec]
    have he : ∑ j, rowCount c i j = 0 := congrFun hcont i
    change lrSign s • (∑ j, rowCount c i j) ≤ (0 : ℚ)
    rw [he, smul_zero]
  · simp only [lrRow, map_zsmul, RationalPolytope.linForm_single]
    have he : (ofHive (R := ℤ) (r := r) d (0, j) : ℚ) = 0 := by rw [hb0, Int.cast_zero]
    rw [he, smul_zero]
  · simp only [lrRow, map_zsmul, RationalPolytope.linForm_single]
    have he : (ofHive (R := ℤ) (r := r) d (Fin.last r, j) : ℚ) = 0 := by rw [hbr, Int.cast_zero]
    rw [he, smul_zero]

/-- The tangent lemma in pattern coordinates, conditional only on WP1's tangent theorem.
The hypothesis is its exact specialization to this LR rational polytope. -/
theorem ofHive_mem_vectorSpan {outer inner μ : Fin r → ℤ}
    (htangent : ∀ {y c : Fin (r + 1) × Fin r → ℚ},
      y ∈ (lrRationalPolytope outer inner μ).toSet →
      (∀ k, RationalPolytope.linForm y ((lrRationalPolytope outer inner μ).A k) =
          (lrRationalPolytope outer inner μ).b k →
        RationalPolytope.linForm c ((lrRationalPolytope outer inner μ).A k) ≤ 0) →
      c ∈ vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet)
    {x : Fin (r + 1) × Fin r → ℚ}
    (hx : x ∈ (lrRationalPolytope outer inner μ).toSet) {c : TriGrid.Vtx → ℤ}
    (h0 : ∀ v, v ∉ TriGrid.Inner r → c v = 0)
    (hs : ∀ p k, TriGrid.Flat r (hiveHeight x) p k → 0 ≤ TriGrid.slack c p k) :
    (fun γ => (ofHive (R := ℤ) (r := r) c γ : ℚ)) ∈
      vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet := by
  apply htangent hx
  intro k hk
  exact ofHive_tangent_rows hx h0 hs ((Fintype.equivFin (LRIneq r r)).symm k) hk

/-- A rhombus flat on the whole fibre is flat on every direction vector.
At a generic point, its flat rhombi have exactly this property. -/
theorem slack_hiveHeight_eq_zero_of_constant {outer inner μ : Fin r → ℤ}
    {c : Fin (r + 1) × Fin r → ℤ}
    (hc : (fun γ => (c γ : ℚ)) ∈
      vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet)
    {p : TriGrid.Vtx} {k : ZMod 6}
    (hflat : ∀ y ∈ (lrRationalPolytope outer inner μ).toSet,
      TriGrid.slack (hiveHeight y) p k = 0) :
    TriGrid.slack (hiveHeight c) p k = 0 := by
  have he : TriGrid.slack (hiveHeight (fun γ => (c γ : ℚ))) p k = 0 :=
    chart_linear_eq_zero (hiveSlackLinear p k) hflat hc
  have hcast (v : TriGrid.Vtx) :
      hiveHeight (fun γ => (c γ : ℚ)) v = (hiveHeight (R := ℤ) c v : ℚ) := by
    exact hiveHeight_intCast c v
  simp only [TriGrid.slack, hcast, ← Int.cast_add, ← Int.cast_sub, Int.cast_eq_zero] at he
  exact he

/-- A rhombus flat at a point generic for the defining inequalities is flat on directions. -/
theorem slack_hiveHeight_eq_zero_of_flat {outer inner μ : Fin r → ℤ}
    {x : Fin (r + 1) × Fin r → ℚ}
    (hgeneric : ∀ k, (∃ y ∈ (lrRationalPolytope outer inner μ).toSet,
      RationalPolytope.linForm y ((lrRationalPolytope outer inner μ).A k) <
        (lrRationalPolytope outer inner μ).b k) →
      RationalPolytope.linForm x ((lrRationalPolytope outer inner μ).A k) <
        (lrRationalPolytope outer inner μ).b k)
    {c : Fin (r + 1) × Fin r → ℤ}
    (hc : (fun γ => (c γ : ℚ)) ∈
      vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet)
    {p : TriGrid.Vtx} {k : ZMod 6} (hf : TriGrid.Flat r (hiveHeight x) p k) :
    TriGrid.slack (hiveHeight c) p k = 0 := by
  obtain ⟨row, hb, hr⟩ := chart_row outer inner μ p k hf.1
  obtain ⟨j, rfl⟩ := (Fintype.equivFin (LRIneq r r)).symm.surjective row
  set row := (Fintype.equivFin (LRIneq r r)).symm j
  apply slack_hiveHeight_eq_zero_of_constant hc
  intro y hy
  rw [hr]
  have hle : RationalPolytope.linForm y (lrRow row) ≤ 0 := by
    rw [toSet_lrRationalPolytope] at hy
    have he := mem_lrPolytope_iff_ineq.1 hy row
    simpa only [hb, Int.cast_zero] using he
  have hz : RationalPolytope.linForm y (lrRow row) = 0 := by
    by_contra hn
    have hlt : RationalPolytope.linForm y (lrRow row) < 0 := lt_of_le_of_ne hle hn
    have hbj : (((lrRationalPolytope outer inner μ).b j : ℤ) : ℚ) = 0 := by
      change ((lrBound outer inner μ row : ℤ) : ℚ) = 0
      rw [hb, Int.cast_zero]
    have hstrict := hgeneric j ⟨y, hy, by rw [hbj]; exact hlt⟩
    rw [hbj] at hstrict
    change RationalPolytope.linForm x (lrRow row) < 0 at hstrict
    have hxzero := hf.2
    rw [hr] at hxzero
    linarith
  rw [hz, neg_zero]

end SkewGT
