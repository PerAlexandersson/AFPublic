/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Polytope
import Mathlib.Tactic

/-! # Signed column sums and arm shape certificates -/

public section

namespace YoungDiagram

/-- The first `n` signed columns, evaluated in row `i`. The weights may be negative
and consecutive ranks need not increase. -/
def signedColumnSum (rank : ℕ → ℕ) (weight : ℕ → ℤ) (n i : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, if i < rank t then weight t else 0

@[simp] theorem signedColumnSum_zero (rank : ℕ → ℕ) (weight : ℕ → ℤ) (i : ℕ) :
    signedColumnSum rank weight 0 i = 0 := by simp [signedColumnSum]

@[simp] theorem signedColumnSum_succ (rank : ℕ → ℕ) (weight : ℕ → ℤ) (n i : ℕ) :
    signedColumnSum rank weight (n + 1) i =
      signedColumnSum rank weight n i + if i < rank n then weight n else 0 := by
  simp [signedColumnSum, Finset.sum_range_succ]

/-- The deterministic shape data selected by the local arm Hom spaces. `shape 0`
is empty, and `shape (j+1)` is the partition on the arrow out of vertex `j`.
Bounds are retained at both ends of each arrow. -/
structure ArmShapeCertificate (rank : ℕ → ℕ) (weight : ℕ → ℤ) (W : ℕ) where
  shape : ℕ → YoungDiagram
  initial : shape 0 = ⊥
  source_bound : ∀ j, j < W → (shape (j + 1)).colLen 0 ≤ rank j
  target_bound : ∀ j, j < W → (shape (j + 1)).colLen 0 ≤ rank (j + 1)
  local_weight : ∀ j, j < W → ∀ i, i < rank j →
    ((shape (j + 1)).rowLen i : ℤ) = (shape j).rowLen i + weight j

namespace ArmShapeCertificate

variable {rank : ℕ → ℕ} {weight : ℕ → ℤ} {W : ℕ}

/-- The incoming arrow shape fits the rank of the current vertex. -/
theorem incoming_bound (C : ArmShapeCertificate rank weight W) {j : ℕ} (hj : j ≤ W) :
    (C.shape j).colLen 0 ≤ rank j := by
  cases j with
  | zero => simp [C.initial]
  | succ j => exact C.target_bound j (by lia)

/-- Padding and the two row bounds extend the local highest-weight equality to
all rows, including rows beyond either endpoint rank. -/
theorem rowLen_step (C : ArmShapeCertificate rank weight W) {j : ℕ} (hj : j < W)
    (i : ℕ) :
    ((C.shape (j + 1)).rowLen i : ℤ) =
      (C.shape j).rowLen i + if i < rank j then weight j else 0 := by
  by_cases hi : i < rank j
  · simpa only [hi, ite_true] using C.local_weight j hj i hi
  · rw [rowLen_eq_zero_of_colLen_le ((C.source_bound j hj).trans (by lia)),
      rowLen_eq_zero_of_colLen_le ((C.incoming_bound (by lia)).trans (by lia))]
    simp [hi]

/-- Every partial partition is uniquely determined by the signed column sums. -/
theorem rowLen_eq (C : ArmShapeCertificate rank weight W) {n : ℕ} (hn : n ≤ W)
    (i : ℕ) : ((C.shape n).rowLen i : ℤ) = signedColumnSum rank weight n i := by
  induction n with
  | zero => simp [C.initial]
  | succ n ih => rw [C.rowLen_step (by lia), signedColumnSum_succ, ih (by lia)]

/-- The forced partial signed sums are nonnegative and weakly decreasing. -/
theorem nonneg (C : ArmShapeCertificate rank weight W) {n : ℕ} (hn : n ≤ W) (i : ℕ) :
    0 ≤ signedColumnSum rank weight n i := by
  rw [← C.rowLen_eq hn i]
  exact Int.natCast_nonneg _

theorem antitone (C : ArmShapeCertificate rank weight W) {n : ℕ} (hn : n ≤ W) :
    Antitone (signedColumnSum rank weight n) := by
  intro i j hij
  rw [← C.rowLen_eq hn i, ← C.rowLen_eq hn j]
  exact_mod_cast (C.shape n).rowLen_anti i j hij

/-- When the next rank decreases, entries past that next rank must vanish.
They do not give a new branching multiplicity. -/
theorem zero_tail (C : ArmShapeCertificate rank weight W) {n i : ℕ}
    (hn : n ≤ W) (hi : rank n ≤ i) : signedColumnSum rank weight n i = 0 := by
  rw [← C.rowLen_eq hn i, rowLen_eq_zero_of_colLen_le ((C.incoming_bound hn).trans hi)]
  rfl

end ArmShapeCertificate

/-- Rank dilation repeats rows, and weight dilation multiplies each row length.
No sign or monotonicity assumption on the weight or rank vectors is needed. -/
theorem signedColumnSum_dilate (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    {M : ℕ} (hM : 0 < M) (N n i : ℕ) :
    signedColumnSum (fun j ↦ M * rank j) (fun j ↦ (N : ℤ) * weight j) n i =
      (N : ℤ) * signedColumnSum rank weight n (i / M) := by
  simp only [signedColumnSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : i < M * rank j ↔ i / M < rank j := by
    rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm]
  by_cases hj : i < M * rank j
  · simp [hj, hi.mp hj]
  · simp [hj, not_congr hi |>.mp hj]

/-- Repeating rows by transposing, stretching and transposing has the expected
floor-division row formula. -/
theorem rowLen_transpose_stretch_transpose (D : YoungDiagram) {M : ℕ} (hM : 0 < M)
    (i : ℕ) : (D.transpose.stretch M).transpose.rowLen i = D.rowLen (i / M) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_transpose, mem_iff_lt_rowLen, rowLen_stretch,
    rowLen_transpose, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
  rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm]
  rfl

/-- Reversal in a dilated rectangle commutes with the row-repetition quotient. -/
theorem reverse_row_div {M m i : ℕ} (hM : 0 < M) (hi : i < M * m) :
    (M * m - 1 - i) / M = m - 1 - i / M := by
  have hdiv : i / M < m := Nat.div_lt_of_lt_mul hi
  have hmod := Nat.mod_lt i hM
  have hdecomp := Nat.mod_add_div i M
  have hsub : M * m - 1 - i + (1 + i) = M * m := by lia
  have hq : m - 1 - i / M + (1 + i / M) = m := by lia
  have hqM := congrArg (fun x : ℕ ↦ M * x) hq
  have hbalance : M * (m - 1 - i / M) + M =
      (M * m - 1 - i) + 1 + i % M := by
    nlinarith only [hqM, hsub, hdecomp]
  apply Nat.div_eq_of_lt_le
  · nlinarith only [hbalance, hmod]
  · nlinarith only [hbalance, Nat.zero_le (i % M)]

/-- Simultaneous row repetition and horizontal stretching of a diagram. -/
@[expose]
def rowColumnDilation (M N : ℕ) (D : YoungDiagram) : YoungDiagram :=
  ((D.transpose.stretch M).transpose).stretch N

@[simp] theorem rowLen_rowColumnDilation (D : YoungDiagram) {M : ℕ} (hM : 0 < M)
    (N i : ℕ) : (rowColumnDilation M N D).rowLen i = N * D.rowLen (i / M) := by
  rw [rowColumnDilation, rowLen_stretch, rowLen_transpose_stretch_transpose D hM]

/-- Horizontal stretching never adds rows; row repetition adds at most `M` copies
of every original row, including when either diagram is empty. -/
theorem colLen_rowColumnDilation_le (D : YoungDiagram) (M N : ℕ) :
    (rowColumnDilation M N D).colLen 0 ≤ M * D.colLen 0 := by
  calc
    _ ≤ (D.transpose.stretch M).transpose.colLen 0 := colLen_stretch_le _ _
    _ = _ := by rw [colLen_transpose, rowLen_stretch, rowLen_transpose]

namespace ArmShapeCertificate

variable {rank : ℕ → ℕ} {weight : ℕ → ℤ} {W : ℕ}

/-- Dilating a scale-one certificate preserves every local condition. This
statement has no nonvanishing hypothesis at the dilated scale. -/
def dilate (C : ArmShapeCertificate rank weight W) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ArmShapeCertificate (fun j ↦ M * rank j) (fun j ↦ (N : ℤ) * weight j) W where
  shape j := rowColumnDilation M N (C.shape j)
  initial := by
    apply rowLen_injective
    funext i
    rw [rowLen_rowColumnDilation _ hM, C.initial]
    simp
  source_bound j hj := (colLen_rowColumnDilation_le _ _ _).trans
    (Nat.mul_le_mul_left M (C.source_bound j hj))
  target_bound j hj := (colLen_rowColumnDilation_le _ _ _).trans
    (Nat.mul_le_mul_left M (C.target_bound j hj))
  local_weight j hj i hi := by
    simp only [rowLen_rowColumnDilation _ hM, Nat.cast_mul]
    rw [C.local_weight j hj (i / M) (Nat.div_lt_of_lt_mul hi)]
    ring

end ArmShapeCertificate

/-- The nonnegative central complement, with its row bounds retained. At rank
zero both shapes are empty, and the coordinate condition has no entries. -/
structure ComplementCertificate (m : ℕ) (L : ℤ) (D nu : YoungDiagram) : Prop where
  left_bound : D.colLen 0 ≤ m
  right_bound : nu.colLen 0 ≤ m
  row_eq : ∀ i, i < m → (nu.rowLen i : ℤ) = L - D.rowLen (m - 1 - i)

namespace ComplementCertificate

/-- The central complement commutes with simultaneous row and column dilation. -/
theorem dilate {m : ℕ} {L : ℤ} {D nu : YoungDiagram}
    (C : ComplementCertificate m L D nu) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ComplementCertificate (M * m) ((N : ℤ) * L)
      (rowColumnDilation M N D) (rowColumnDilation M N nu) := by
  refine ⟨(colLen_rowColumnDilation_le _ _ _).trans
    (Nat.mul_le_mul_left M C.left_bound), (colLen_rowColumnDilation_le _ _ _).trans
    (Nat.mul_le_mul_left M C.right_bound), ?_⟩
  intro i hi
  simp only [rowLen_rowColumnDilation _ hM, Nat.cast_mul, reverse_row_div hM hi]
  rw [C.row_eq (i / M) (Nat.div_lt_of_lt_mul hi)]
  ring

end ComplementCertificate

end YoungDiagram
