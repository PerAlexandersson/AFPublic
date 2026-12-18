/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import AFPublic.Shared.Combinatorics.GelfandTsetlin.Stretch
public import AFPublic.Shared.Combinatorics.GelfandTsetlin.Skew

/-!
# Littlewood–Richardson tableaux as lattice points of a rational polytope

Fix `r` rows and let `ν/λ` be a skew shape and `μ` a content, all with at most `r` rows.  The
entries of a Littlewood–Richardson tableau `S` of shape `ν/λ` and content `μ`
(`TauCeti.LRTableau λ ν μ`) lie in row `i` below `i + 1 ≤ r`
(`TauCeti.LRTableau.entry_le`), so `S` is a skew tableau in the letters `0, …, r - 1`.  Its
skew Gelfand–Tsetlin pattern (`SkewGT.IsPattern`, with the letter `k` of `S` playing the role of
the letter `k + 1` of the pattern) is

`x (i, j) = λ_j + #{entries of row j smaller than i}`, `0 ≤ i ≤ r`, `j < r`.

Its content is `μ`, and the lattice condition on the reading word of `S` becomes the homogeneous
linear inequalities `SkewGT.IsLattice`: for every letter `i` and row `t`, the rows up to `t`
hold the letter `i + 1` at most as often as the rows above `t` hold `i`.  Conversely, an integral
point of the resulting polytope `SkewGT.lrPolytope ν λ μ` is the pattern of exactly one
Littlewood–Richardson tableau (`SkewGT.lrTableauEquiv`).  Without the content and lattice
conditions, the same construction identifies all skew tableaux in the letters `0, …, r - 1` with
the integral skew GT patterns (`SkewGT.skewTableauEquiv`).

All constraints are linear and homogeneous in the point and the data `(ν, λ, μ)`, so the polytope
of the stretched data is the dilation (`SkewGT.natCast_smul_lrPolytope`), and the stretched
Littlewood–Richardson coefficient counts the lattice points of the dilated rational polytope
(`SkewGT.card_intPoints_nsmul_lrPolytope`):

`|n P ∩ ℤ^M| = c^{nν}_{nλ, nμ}` for `n ≥ 1`.

The stretched diagram `nλ` is `YoungDiagram.stretch n λ`, whose row lengths are `n λ_i`.

Unlike the flagged Kostka polytopes, the lattice inequalities are not coordinate boxes; they are
the obstruction to transferring the snake and rounding arguments to Littlewood–Richardson
coefficients.
-/

public section

open Finset
open scoped Pointwise

/-! ### Stretched Young diagrams -/

namespace YoungDiagram

/-- Stretched row lengths are weakly decreasing. -/
theorem antitone_mul_rowLen (n : ℕ) (D : YoungDiagram) (k : ℕ) :
    Antitone fun i : Fin k => n * D.rowLen i :=
  fun _ _ h => Nat.mul_le_mul_left n (D.rowLen_anti _ _ h)

/-- The **stretched diagram** `nD`, whose row `i` has length `n * D.rowLen i`. -/
@[expose]
def stretch (n : ℕ) (D : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (D.colLen 0) => n * D.rowLen i) (antitone_mul_rowLen n D _)

/-- The rows of the stretched diagram are stretched. -/
@[simp]
theorem rowLen_stretch (n : ℕ) (D : YoungDiagram) (i : ℕ) :
    (D.stretch n).rowLen i = n * D.rowLen i := by
  by_cases hi : i < D.colLen 0
  · exact rowLen_ofRowLensFin (fun i : Fin (D.colLen 0) => n * D.rowLen i) _ ⟨i, hi⟩
  · rw [stretch, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le (not_lt.mp hi), Nat.mul_zero]

/-- Stretching does not add rows. -/
theorem colLen_stretch_le (n : ℕ) (D : YoungDiagram) : (D.stretch n).colLen 0 ≤ D.colLen 0 :=
  colLen_zero_ofRowLensFin_le _ _

/-- The stretched diagram, read off any number `k` of rows containing `D`. -/
theorem stretch_eq_ofRowLensFin {k : ℕ} (n : ℕ) {D : YoungDiagram} (hD : D.colLen 0 ≤ k) :
    D.stretch n = ofRowLensFin (fun j : Fin k => n * D.rowLen j) (antitone_mul_rowLen n D k) := by
  refine rowLen_injective (funext fun i => ?_)
  rw [rowLen_stretch]
  by_cases hi : i < k
  · exact (rowLen_ofRowLensFin (fun j : Fin k => n * D.rowLen j) _ ⟨i, hi⟩).symm
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le (hD.trans (not_lt.mp hi)), Nat.mul_zero]

end YoungDiagram

namespace SkewGT

variable {R : Type*} {m r : ℕ}

/-! ### The lattice condition -/

/-- `rowCount x i j = x (i + 1, j) - x (i, j)`: for the pattern of a tableau, the number of
entries `i + 1` in row `j` (letters `1, …, m`, stored on `Fin m`). -/
@[expose]
def rowCount [Sub R] (x : Fin (m + 1) × Fin r → R) (i : Fin m) (j : Fin r) : R :=
  x (i.succ, j) - x (i.castSucc, j)

/-- The **lattice condition**: for every letter `i` and row `t`, the rows up to `t` contain the
letter `i + 1` at most as often as the rows above `t` contain `i`.  For the pattern of a tableau
this says that its reading word (rows from the top, each from right to left) is a lattice word. -/
@[expose]
def IsLattice [AddCommGroup R] [Preorder R] (x : Fin (m + 1) × Fin r → R) : Prop :=
  ∀ (i i' : Fin m), (i' : ℕ) = i + 1 → ∀ t : Fin r,
    ∑ j ∈ Iic t, rowCount x i' j ≤ ∑ j ∈ Iio t, rowCount x i j

/-- The **Littlewood–Richardson polytope** of skew shape `outer / inner` and content `μ`: the
skew GT patterns of that shape and content satisfying the lattice condition. -/
@[expose]
def lrPolytope [AddCommGroup R] [Preorder R] (outer inner : Fin r → R) (μ : Fin m → R) :
    Set (Fin (m + 1) × Fin r → R) :=
  {x | IsPattern outer inner x ∧ content x = μ ∧ IsLattice x}

/-- Membership in the Littlewood–Richardson polytope, unfolded. -/
theorem mem_lrPolytope [AddCommGroup R] [Preorder R] {outer inner : Fin r → R} {μ : Fin m → R}
    {x : Fin (m + 1) × Fin r → R} :
    x ∈ lrPolytope outer inner μ ↔ IsPattern outer inner x ∧ content x = μ ∧ IsLattice x :=
  Iff.rfl

section Ordered

variable [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The lattice condition is closed under addition. -/
theorem isLattice_add {x y : Fin (m + 1) × Fin r → R} (hx : IsLattice x) (hy : IsLattice y) :
    IsLattice (x + y) := by
  intro i i' h t
  simp only [rowCount, Pi.add_apply, add_sub_add_comm, sum_add_distrib]
  exact add_le_add (hx i i' h t) (hy i i' h t)

/-- The lattice condition is closed under scaling by natural numbers. -/
theorem isLattice_nsmul {x : Fin (m + 1) × Fin r → R} (hx : IsLattice x) (n : ℕ) :
    IsLattice (n • x) := by
  intro i i' h t
  simp only [rowCount, Pi.smul_apply, ← smul_sub, ← smul_sum]
  exact nsmul_le_nsmul_right (hx i i' h t) n

/-- Littlewood–Richardson polytopes add: the constraints are linear in the point and the data. -/
theorem add_mem_lrPolytope {outer inner outer' inner' : Fin r → R} {μ μ' : Fin m → R}
    {x y : Fin (m + 1) × Fin r → R} (hx : x ∈ lrPolytope outer inner μ)
    (hy : y ∈ lrPolytope outer' inner' μ') :
    x + y ∈ lrPolytope (outer + outer') (inner + inner') (μ + μ') :=
  ⟨isPattern_add hx.1 hy.1, by rw [content_add, hx.2.1, hy.2.1], isLattice_add hx.2.2 hy.2.2⟩

/-- Littlewood–Richardson polytopes scale by natural numbers. -/
theorem nsmul_mem_lrPolytope {outer inner : Fin r → R} {μ : Fin m → R}
    {x : Fin (m + 1) × Fin r → R} (hx : x ∈ lrPolytope outer inner μ) (n : ℕ) :
    n • x ∈ lrPolytope (n • outer) (n • inner) (n • μ) :=
  ⟨isPattern_nsmul hx.1 n, by rw [content_nsmul, hx.2.1], isLattice_nsmul hx.2.2 n⟩

end Ordered

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The lattice condition is closed under scaling by nonnegative scalars. -/
theorem isLattice_smul {x : Fin (m + 1) × Fin r → K} (hx : IsLattice x) {c : K} (hc : 0 ≤ c) :
    IsLattice (c • x) := by
  intro i i' h t
  simp only [rowCount, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hx i i' h t) hc

/-- Littlewood–Richardson polytopes scale by nonnegative scalars. -/
theorem smul_mem_lrPolytope {outer inner : Fin r → K} {μ : Fin m → K}
    {x : Fin (m + 1) × Fin r → K} (hx : x ∈ lrPolytope outer inner μ) {c : K} (hc : 0 ≤ c) :
    c • x ∈ lrPolytope (c • outer) (c • inner) (c • μ) :=
  ⟨isPattern_smul hx.1 hc, by rw [content_smul, hx.2.1], isLattice_smul hx.2.2 hc⟩

/-- **Dilation of Littlewood–Richardson polytopes**: `n P(ν/λ, μ) = P(nν/nλ, nμ)` for `n ≠ 0`,
the dilation being the pointwise scaling `(n : K) • P`. -/
theorem natCast_smul_lrPolytope (outer inner : Fin r → K) (μ : Fin m → K) {n : ℕ} (hn : n ≠ 0) :
    (n : K) • lrPolytope outer inner μ = lrPolytope (n • outer) (n • inner) (n • μ) := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Nat.cast_smul_eq_nsmul K]
    exact nsmul_mem_lrPolytope hy n
  · intro hx
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    refine ⟨(n : K)⁻¹ • x, ?_, ?_⟩
    · have := smul_mem_lrPolytope hx (c := (n : K)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg n))
      simpa only [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn', one_smul] using this
    · rw [smul_smul, mul_inv_cancel₀ hn', one_smul]

/-- An integral array satisfies the lattice condition iff its image over an ordered field does. -/
theorem isLattice_intCast_iff {z : Fin (m + 1) × Fin r → ℤ} :
    IsLattice (fun γ => (z γ : K)) ↔ IsLattice z := by
  constructor <;> intro h i i' hi t <;> have := h i i' hi t <;>
    simp only [rowCount] at this ⊢ <;> exact_mod_cast this

/-- Integral points of the Littlewood–Richardson polytope of integral data are its integral
points. -/
theorem mem_lrPolytope_intCast {outer inner : Fin r → ℤ} {μ : Fin m → ℤ}
    {z : Fin (m + 1) × Fin r → ℤ} :
    (fun γ => (z γ : K)) ∈ lrPolytope (fun j => (outer j : K)) (fun j => (inner j : K))
        (fun i => (μ i : K)) ↔ z ∈ lrPolytope outer inner μ := by
  simp only [mem_lrPolytope, isPattern_intCast_iff, isLattice_intCast_iff, funext_iff,
    content_intCast, Int.cast_inj]

end Field

/-! ### Littlewood–Richardson tableaux and lattice points -/

/-- The first `r` row lengths of a Young diagram, as integers. -/
@[expose]
def shapeVec (r : ℕ) (D : YoungDiagram) : Fin r → ℤ :=
  fun j => (D.rowLen j : ℤ)

/-- A sum over `Iic t` in `Fin r` is a sum over `range (t + 1)`. -/
private theorem sum_Iic_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (t : Fin r) :
    ∑ j ∈ Iic t, f j = ∑ n ∈ range (t + 1), f n := by
  simpa [Nat.range_succ_eq_Iic] using (sum_map (Iic t) Fin.valEmbedding f).symm

/-- A sum over `Iio t` in `Fin r` is a sum over `range t`. -/
private theorem sum_Iio_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (t : Fin r) :
    ∑ j ∈ Iio t, f j = ∑ n ∈ range t, f n := by
  simpa [Nat.Iio_eq_range] using (sum_map (Iio t) Fin.valEmbedding f).symm

/-- The skew Gelfand–Tsetlin pattern of a skew tableau in `r` rows and the letters
`0, …, r - 1`: `x (i, j) = λ_j + #{entries of row j smaller than i}`. -/
def ofSkewTableau {inner outer : YoungDiagram}
    (S : TauCeti.SkewSemistandardYoungTableau inner outer) : Fin (r + 1) × Fin r → ℤ :=
  fun γ => ((inner.rowLen γ.2 + ∑ k ∈ range γ.1, S.rowCount γ.2 k : ℕ) : ℤ)

variable {inner outer μ : YoungDiagram}

/-- In a skew tableau with entries below `r`, the letters below any `x ≥ r` fill each row. -/
private theorem sum_range_rowCount_of_bounded
    {S : TauCeti.SkewSemistandardYoungTableau inner outer}
    (hS : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → S i j < r) (j : ℕ) {x : ℕ} (hx : r ≤ x) :
    ∑ k ∈ range x, S.rowCount j k = outer.rowLen j - inner.rowLen j :=
  S.sum_range_rowCount_of_forall_lt fun c hi ho => (hS j c (by
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    lia)).trans_le hx

/-- A skew tableau with entries below `r` uses no letter `k ≥ r`. -/
private theorem rowCount_eq_zero_of_bounded
    {S : TauCeti.SkewSemistandardYoungTableau inner outer}
    (hS : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → S i j < r) (j : ℕ) {k : ℕ} (hk : r ≤ k) :
    S.rowCount j k = 0 := by
  have h := sum_range_rowCount_of_bounded hS j (Nat.le_succ_of_le hk)
  rw [sum_range_succ, sum_range_rowCount_of_bounded hS j hk] at h
  lia

/-- The entries of a Littlewood–Richardson tableau whose outer shape has at most `r` rows are
below `r`. -/
theorem _root_.TauCeti.LRTableau.entry_lt (S : TauCeti.LRTableau inner outer μ)
    (hout : outer.colLen 0 ≤ r) : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → S.1 i j < r :=
  fun i j hc => (S.entry_le i j).trans_lt ((YoungDiagram.lt_colLen_zero_of_mem
    ((YoungDiagram.mem_cells _).mp (mem_sdiff.mp hc).1)).trans_le hout)

/-- The rows of the pattern of a skew tableau grow by the row counts. -/
private theorem ofSkewTableau_succ {inner outer : YoungDiagram}
    (S : TauCeti.SkewSemistandardYoungTableau inner outer) (i : Fin r) (j : Fin r) :
    ofSkewTableau S (i.succ, j) = ofSkewTableau S (i.castSucc, j) + S.rowCount j i := by
  simp only [ofSkewTableau, Fin.val_succ, Fin.val_castSucc, sum_range_succ]
  push_cast
  ring

/-- The pattern of a skew tableau records its row counts. -/
@[simp]
theorem rowCount_ofSkewTableau {inner outer : YoungDiagram}
    (S : TauCeti.SkewSemistandardYoungTableau inner outer) (i j : Fin r) :
    rowCount (ofSkewTableau S) i j = S.rowCount j i := by
  rw [rowCount, ofSkewTableau_succ]
  ring

/-- The pattern of a skew tableau with entries below `r` is a skew GT pattern. -/
theorem isPattern_ofSkewTableau {S : TauCeti.SkewSemistandardYoungTableau inner outer}
    (hS : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → S i j < r) :
    IsPattern (shapeVec r outer) (shapeVec r inner) (ofSkewTableau S) := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j => ?_, fun i j j' hj => ?_⟩
  · simp [ofSkewTableau, shapeVec]
  · simp only [ofSkewTableau, Fin.val_last, shapeVec]
    rw [sum_range_rowCount_of_bounded hS j le_rfl,
      Nat.add_sub_cancel' (YoungDiagram.rowLen_le_of_le S.le j)]
  · rw [ofSkewTableau_succ]
    lia
  · simp only [ofSkewTableau, Fin.val_succ, Fin.val_castSucc, hj, Nat.cast_le]
    exact S.rowLen_add_sum_range_rowCount_succ_le j i

/-- The content of the pattern of a skew tableau is its content. -/
theorem content_ofSkewTableau (S : TauCeti.SkewSemistandardYoungTableau inner outer)
    (hout : outer.colLen 0 ≤ r) (i : Fin r) :
    content (ofSkewTableau S) i = (S.content i : ℤ) := by
  change ∑ j, rowCount (ofSkewTableau S) i j = (S.content i : ℤ)
  rw [sum_congr rfl fun j _ => rowCount_ofSkewTableau S i j,
    Fin.sum_univ_eq_sum_range (fun j => (S.rowCount j i : ℤ)) r, ← Nat.cast_sum,
    S.sum_range_rowCount_eq_content i hout]

/-- The pattern of a skew tableau whose reading word is a lattice word satisfies the lattice
condition. -/
theorem isLattice_ofSkewTableau {S : TauCeti.SkewSemistandardYoungTableau inner outer}
    (h : S.readingWord.IsLatticeWord) : IsLattice (ofSkewTableau (r := r) S) := by
  intro i i' hi t
  simp only [rowCount_ofSkewTableau]
  rw [sum_Iic_fin (fun j => (S.rowCount j i' : ℤ)),
    sum_Iio_fin (fun j => (S.rowCount j i : ℤ)), hi]
  exact_mod_cast (S.isLatticeWord_readingWord_iff.mp h) i t

/-- The pattern of a Littlewood–Richardson tableau lies in the Littlewood–Richardson polytope. -/
theorem ofSkewTableau_mem_lrPolytope (S : TauCeti.LRTableau inner outer μ)
    (hout : outer.colLen 0 ≤ r) :
    ofSkewTableau S.1 ∈ lrPolytope (shapeVec r outer) (shapeVec r inner) (shapeVec r μ) :=
  ⟨isPattern_ofSkewTableau (S.entry_lt hout), funext fun i => by
    rw [content_ofSkewTableau S.1 hout i, S.2.1]
    rfl, isLattice_ofSkewTableau S.2.2⟩

end SkewGT

end

/-! #### From lattice points to tableaux -/

public section

open Finset
open scoped Pointwise

namespace SkewGT

variable {r : ℕ} {inner outer μ : YoungDiagram}

section OfPoint

variable {z : Fin (r + 1) × Fin r → ℤ}

/-- The row counts read off an integral point: `z (k + 1, j) - z (k, j)` letters `k` in row
`j`, for `j, k < r`. -/
private def pointCount (z : Fin (r + 1) × Fin r → ℤ) (j k : ℕ) : ℕ :=
  if h : j < r ∧ k < r then
    (z (⟨k + 1, by lia⟩, ⟨j, h.1⟩) - z (⟨k, by lia⟩, ⟨j, h.1⟩)).toNat
  else 0

private theorem pointCount_of_le {j k : ℕ} (hk : r ≤ k) : pointCount z j k = 0 :=
  dite_eq_right_iff.mpr fun h => absurd h.2 (by lia)

private theorem pointCount_of_le_row {j k : ℕ} (hj : r ≤ j) : pointCount z j k = 0 :=
  dite_eq_right_iff.mpr fun h => absurd h.1 (by lia)

section Pattern

variable (hz : IsPattern (shapeVec r outer) (shapeVec r inner) z)
include hz

private theorem pointCount_cast {j k : ℕ} (hj : j < r) (hk : k < r) :
    (pointCount z j k : ℤ) = z (⟨k + 1, by lia⟩, ⟨j, hj⟩) - z (⟨k, by lia⟩, ⟨j, hj⟩) := by
  have h := hz.le_succ ⟨k, hk⟩ ⟨j, hj⟩
  simp only [Fin.succ_mk, Fin.castSucc_mk] at h
  rw [pointCount, dite_eq_left ⟨hj, hk⟩, Int.toNat_of_nonneg (by lia)]

/-- The partial row sums of the counts of a point recover its coordinates. -/
private theorem rowLen_add_sum_pointCount {j : ℕ} (hj : j < r) {x : ℕ} (hx : x ≤ r) :
    ((inner.rowLen j + ∑ k ∈ range x, pointCount z j k : ℕ) : ℤ) =
      z (⟨x, by lia⟩, ⟨j, hj⟩) := by
  induction x with
  | zero => simpa [shapeVec] using (hz.zero_level ⟨j, hj⟩).symm
  | succ x ih =>
    rw [sum_range_succ, ← add_assoc, Nat.cast_add, ih (by lia), pointCount_cast hz hj (by lia)]
    ring

/-- A row of a point has the counts of the skew shape. -/
private theorem sum_pointCount (hout : outer.colLen 0 ≤ r) (j : ℕ) {x : ℕ} (hx : r ≤ x) :
    ∑ k ∈ range x, pointCount z j k = outer.rowLen j - inner.rowLen j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [sum_range_add, sum_eq_zero fun k (_ : k ∈ range d) => pointCount_of_le (by lia), add_zero]
  by_cases hj : j < r
  · have h := rowLen_add_sum_pointCount hz hj (le_refl r)
    have hl := hz.last_level ⟨j, hj⟩
    simp only [shapeVec] at hl
    rw [show (⟨r, by lia⟩ : Fin (r + 1)) = Fin.last r from rfl, hl] at h
    lia
  · rw [sum_eq_zero fun k _ => pointCount_of_le_row (by lia),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hout.trans (not_lt.mp hj)), Nat.zero_sub]

/-- The column sums of the counts of a point are its content. -/
private theorem sum_pointCount_col (hc : content z = shapeVec r μ) (hμ : μ.colLen 0 ≤ r) (k : ℕ)
    {x : ℕ} (hx : r ≤ x) :
    ∑ j ∈ range x, pointCount z j k = μ.rowLen k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [sum_range_add, sum_eq_zero fun j (_ : j ∈ range d) => pointCount_of_le_row (by lia),
    add_zero]
  by_cases hk : k < r
  · have hc := congrFun hc ⟨k, hk⟩
    simp only [content, shapeVec] at hc
    have h : ∑ j ∈ range r, (pointCount z j k : ℤ) = μ.rowLen k := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (pointCount z j k : ℤ)) r, ← hc]
      exact sum_congr rfl fun j _ => pointCount_cast hz j.isLt hk
    exact_mod_cast h
  · rw [sum_eq_zero fun j _ => pointCount_of_le (by lia),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (not_lt.mp hk))]

/-- The lattice inequalities of a point, for its counts. -/
private theorem rowCount_eq_pointCount {k : ℕ} (hk : k < r) (j : Fin r) :
    rowCount z ⟨k, hk⟩ j = (pointCount z j k : ℤ) :=
  (pointCount_cast hz j.isLt hk).symm

private theorem inner_le_outer (hin : inner.colLen 0 ≤ r) : inner ≤ outer :=
  YoungDiagram.le_of_forall_rowLen_le fun j => by
    by_cases hj : j < r
    · simpa [shapeVec] using hz.le_lam ⟨j, hj⟩
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hin.trans (not_lt.mp hj))]
      exact Nat.zero_le _

/-- Column strictness of the counts of a point: its interlacing inequalities. -/
private theorem pointCount_col (hin : inner.colLen 0 ≤ r) (hout : outer.colLen 0 ≤ r) (i x : ℕ) :
    inner.rowLen (i + 1) + ∑ l ∈ range (x + 1), pointCount z (i + 1) l ≤
      inner.rowLen i + ∑ l ∈ range x, pointCount z i l := by
  by_cases hi : i + 1 < r
  swap
  · rw [sum_eq_zero fun l _ => pointCount_of_le_row (by lia),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hin.trans (by lia))]
    lia
  by_cases hx : x < r
  · rw [← Nat.cast_le (α := ℤ), rowLen_add_sum_pointCount hz hi hx,
      rowLen_add_sum_pointCount hz (by lia : i < r) hx.le]
    exact hz.succ_le ⟨x, hx⟩ ⟨i, by lia⟩ ⟨i + 1, hi⟩ rfl
  · have hle := inner_le_outer hz hin
    rw [sum_pointCount hz hout (i + 1) (x := x + 1) (by lia),
      sum_pointCount hz hout i (x := x) (by lia)]
    have h1 := YoungDiagram.rowLen_le_of_le hle i
    have h2 := YoungDiagram.rowLen_le_of_le hle (i + 1)
    have h3 := outer.rowLen_anti i (i + 1) (Nat.le_succ i)
    lia

/-- The skew tableau of a point of the Littlewood–Richardson polytope. -/
private def toSkewTableau (hin : inner.colLen 0 ≤ r) (hout : outer.colLen 0 ≤ r) :
    TauCeti.SkewSemistandardYoungTableau inner outer :=
  TauCeti.SkewSemistandardYoungTableau.ofRowCount (inner_le_outer hz hin) r (pointCount z)
    (fun j => sum_pointCount hz hout j le_rfl) (pointCount_col hz hin hout)

private theorem rowCount_toSkewTableau (hin : inner.colLen 0 ≤ r) (hout : outer.colLen 0 ≤ r)
    (j k : ℕ) : (toSkewTableau hz hin hout).rowCount j k = pointCount z j k :=
  TauCeti.SkewSemistandardYoungTableau.rowCount_ofRowCount _ _ _
    (fun _ _ hl => pointCount_of_le hl) j k

/-- The entries of the skew tableau of a point are below `r`. -/
private theorem toSkewTableau_lt (hin : inner.colLen 0 ≤ r) (hout : outer.colLen 0 ≤ r) :
    ∀ i j, (i, j) ∈ outer.cells \ inner.cells → toSkewTableau hz hin hout i j < r := by
  intro i j hc
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hc
  refine not_le.mp fun hr => ?_
  have h := (TauCeti.SkewSemistandardYoungTableau.le_ofRowCount_iff _ _ _ hc.2 hc.1).mp hr
  rw [sum_pointCount hz hout i le_rfl] at h
  lia

/-- The pattern of the skew tableau of a point is the point. -/
private theorem ofSkewTableau_toSkewTableau (hin : inner.colLen 0 ≤ r)
    (hout : outer.colLen 0 ≤ r) : ofSkewTableau (toSkewTableau hz hin hout) = z := by
  funext γ
  simp only [ofSkewTableau, rowCount_toSkewTableau]
  exact rowLen_add_sum_pointCount hz γ.2.isLt (Nat.lt_succ_iff.mp γ.1.isLt)

end Pattern

/-- The skew tableau of a point is a Littlewood–Richardson tableau. -/
private theorem toSkewTableau_isLR
    (hz : z ∈ lrPolytope (shapeVec r outer) (shapeVec r inner) (shapeVec r μ))
    (hin : inner.colLen 0 ≤ r) (hout : outer.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) :
    ⇑(toSkewTableau hz.1 hin hout).content = μ.rowLen ∧
      (toSkewTableau hz.1 hin hout).readingWord.IsLatticeWord := by
  refine ⟨funext fun k => ?_,
    (toSkewTableau hz.1 hin hout).isLatticeWord_readingWord_iff.mpr fun k x => ?_⟩
  · rw [← (toSkewTableau hz.1 hin hout).sum_range_rowCount_eq_content k hout]
    simp only [rowCount_toSkewTableau]
    exact sum_pointCount_col hz.1 hz.2.1 hμ k le_rfl
  · simp only [rowCount_toSkewTableau]
    by_cases hk : k + 1 < r
    swap
    · rw [sum_eq_zero fun j _ => pointCount_of_le (by lia)]
      exact Nat.zero_le _
    by_cases hx : x < r
    · have h := hz.2.2 ⟨k, by lia⟩ ⟨k + 1, hk⟩ rfl ⟨x, hx⟩
      simp only [rowCount_eq_pointCount hz.1] at h
      rw [sum_Iic_fin (fun n => (pointCount z n (k + 1) : ℤ)) ⟨x, hx⟩,
        sum_Iio_fin (fun n => (pointCount z n k : ℤ)) ⟨x, hx⟩] at h
      exact_mod_cast h
    · rw [sum_pointCount_col hz.1 hz.2.1 hμ _ (x := x + 1) (by lia),
        sum_pointCount_col hz.1 hz.2.1 hμ _ (x := x) (by lia)]
      exact μ.rowLen_anti k (k + 1) (Nat.le_succ k)

end OfPoint

/-- The counts read off the pattern of a skew tableau with entries below `r` are its row
counts. -/
private theorem pointCount_ofSkewTableau {S : TauCeti.SkewSemistandardYoungTableau inner outer}
    (hS : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → S i j < r) (hout : outer.colLen 0 ≤ r)
    (j k : ℕ) : pointCount (ofSkewTableau (r := r) S) j k = S.rowCount j k := by
  by_cases h : j < r ∧ k < r
  · rw [pointCount, dite_eq_left h]
    simp only [ofSkewTableau, sum_range_succ]
    lia
  · rw [pointCount, dite_eq_right_iff.mpr fun h' => absurd h' h]
    rcases not_and_or.mp h with hj | hk
    · exact (S.rowCount_eq_zero_of_colLen_le (hout.trans (not_lt.mp hj)) k).symm
    · exact (rowCount_eq_zero_of_bounded hS j (not_lt.mp hk)).symm

/-- **Skew tableaux are the integral skew Gelfand–Tsetlin patterns.**  For a skew shape
`ν/λ` with at most `r` rows, the pattern `SkewGT.ofSkewTableau` is a bijection from the skew
tableaux of shape `ν/λ` in the letters `0, …, r - 1` onto the integral skew GT patterns of shape
`ν/λ` in `ℤ^{(r+1) r}`.  It carries the content of a tableau to the content of its pattern
(`SkewGT.content_ofSkewTableau`). -/
noncomputable def skewTableauEquiv (hout : outer.colLen 0 ≤ r) (hin : inner.colLen 0 ≤ r) :
    TauCeti.BoundedSkewSSYT r inner outer ≃ {z : Fin (r + 1) × Fin r → ℤ //
      IsPattern (shapeVec r outer) (shapeVec r inner) z} where
  toFun S := ⟨ofSkewTableau S.1, isPattern_ofSkewTableau S.2⟩
  invFun z := ⟨toSkewTableau z.2 hin hout, toSkewTableau_lt z.2 hin hout⟩
  left_inv S := Subtype.ext <| TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq
    fun j k => by
      rw [rowCount_toSkewTableau]
      exact pointCount_ofSkewTableau S.2 hout j k
  right_inv z := Subtype.ext (ofSkewTableau_toSkewTableau z.2 hin hout)

/-- The pattern of a skew tableau, under `SkewGT.skewTableauEquiv`. -/
@[simp]
theorem coe_skewTableauEquiv_apply (hout : outer.colLen 0 ≤ r) (hin : inner.colLen 0 ≤ r)
    (S : TauCeti.BoundedSkewSSYT r inner outer) :
    (skewTableauEquiv hout hin S : Fin (r + 1) × Fin r → ℤ) = ofSkewTableau S.1 := by
  simp only [skewTableauEquiv, Equiv.coe_fn_mk]

/-- **Littlewood–Richardson tableaux are the lattice points of the Littlewood–Richardson
polytope.**  For a skew shape `ν/λ` and a content `μ` with at most `r` rows, the skew GT
pattern `SkewGT.ofSkewTableau` is a bijection from the Littlewood–Richardson tableaux of shape
`ν/λ` and content `μ` onto the integral points of `SkewGT.lrPolytope ν λ μ` in `ℤ^{(r+1) r}`. -/
noncomputable def lrTableauEquiv (hout : outer.colLen 0 ≤ r) (hin : inner.colLen 0 ≤ r)
    (hμ : μ.colLen 0 ≤ r) :
    TauCeti.LRTableau inner outer μ ≃ {z : Fin (r + 1) × Fin r → ℤ //
      z ∈ lrPolytope (shapeVec r outer) (shapeVec r inner) (shapeVec r μ)} where
  toFun S := ⟨ofSkewTableau S.1, ofSkewTableau_mem_lrPolytope S hout⟩
  invFun z := ⟨toSkewTableau z.2.1 hin hout, toSkewTableau_isLR z.2 hin hout hμ⟩
  left_inv S := Subtype.ext <| TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq
    fun j k => by
      rw [rowCount_toSkewTableau]
      exact pointCount_ofSkewTableau (S.entry_lt hout) hout j k
  right_inv z := Subtype.ext (ofSkewTableau_toSkewTableau z.2.1 hin hout)

/-- The pattern of a Littlewood–Richardson tableau, under `SkewGT.lrTableauEquiv`. -/
@[simp]
theorem coe_lrTableauEquiv_apply (hout : outer.colLen 0 ≤ r) (hin : inner.colLen 0 ≤ r)
    (hμ : μ.colLen 0 ≤ r) (S : TauCeti.LRTableau inner outer μ) :
    (lrTableauEquiv hout hin hμ S : Fin (r + 1) × Fin r → ℤ) = ofSkewTableau S.1 := by
  simp only [lrTableauEquiv, Equiv.coe_fn_mk]

/-- The **Littlewood–Richardson coefficient** `c^ν_{λ μ}` is the number of integral points of the
Littlewood–Richardson polytope, for any number `r` of rows containing `ν`, `λ` and `μ`. -/
theorem card_lrTableau_eq_card_intPoints (hout : outer.colLen 0 ≤ r)
    (hin : inner.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) :
    Nat.card (TauCeti.LRTableau inner outer μ) =
      Nat.card {z : Fin (r + 1) × Fin r → ℤ //
        z ∈ lrPolytope (shapeVec r outer) (shapeVec r inner) (shapeVec r μ)} :=
  Nat.card_congr (lrTableauEquiv hout hin hμ)

/-- Stretching a diagram stretches its row vector. -/
@[simp]
theorem shapeVec_stretch (n : ℕ) (D : YoungDiagram) :
    shapeVec r (D.stretch n) = n • shapeVec r D := by
  funext j
  simp [shapeVec]

/-- **Stretching.**  For a skew shape `ν/λ` and a content `μ` with at most `r` rows, the
integral points of the dilated rational polytope `n P(ν/λ, μ)` are counted by the stretched
Littlewood–Richardson coefficient `c^{nν}_{nλ, nμ}`, for every `n ≥ 1`. -/
theorem card_intPoints_nsmul_lrPolytope (hout : outer.colLen 0 ≤ r)
    (hin : inner.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {z : Fin (r + 1) × Fin r → ℤ // (fun γ => (z γ : ℚ)) ∈
        (n : ℚ) • lrPolytope (fun j => (shapeVec r outer j : ℚ))
          (fun j => (shapeVec r inner j : ℚ)) (fun i => (shapeVec r μ i : ℚ))} =
      Nat.card (TauCeti.LRTableau (inner.stretch n) (outer.stretch n) (μ.stretch n)) := by
  have hP : (n : ℚ) • lrPolytope (fun j => (shapeVec r outer j : ℚ))
      (fun j => (shapeVec r inner j : ℚ)) (fun i => (shapeVec r μ i : ℚ)) =
      lrPolytope (fun j => (shapeVec r (outer.stretch n) j : ℚ))
        (fun j => (shapeVec r (inner.stretch n) j : ℚ))
        (fun i => (shapeVec r (μ.stretch n) i : ℚ)) := by
    rw [natCast_smul_lrPolytope _ _ _ (by lia)]
    congr 1 <;> funext <;> simp
  rw [hP, Nat.card_congr (Equiv.subtypeEquivRight fun z => mem_lrPolytope_intCast),
    card_lrTableau_eq_card_intPoints ((YoungDiagram.colLen_stretch_le n _).trans hout)
      ((YoungDiagram.colLen_stretch_le n _).trans hin)
      ((YoungDiagram.colLen_stretch_le n _).trans hμ)]

end SkewGT
