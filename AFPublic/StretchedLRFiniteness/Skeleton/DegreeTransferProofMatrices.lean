/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Discrete matrix finiteness for degree transfer -/

@[expose] public section

noncomputable section

namespace DegreeTransferMatrices

open Matrix
open scoped Kronecker

/-- The fixed denominator lattice, with a positive real denominator. -/
def grid (d : ℝ) : Set ℝ := Set.range fun z : ℤ ↦ (z : ℝ) / d

/-- Bounded portions of a fixed denominator lattice are finite. -/
theorem finite_grid_interval {d : ℝ} (hd : 0 < d) (c : ℝ) :
    {x | x ∈ grid d ∧ |x| ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c * d)
  refine ((Set.finite_Icc (-(N : ℤ)) N).image (fun z : ℤ ↦ (z : ℝ) / d)).subset ?_
  rintro x ⟨⟨z, rfl⟩, hx⟩
  refine ⟨z, ?_, rfl⟩
  have hz : |(z : ℝ)| ≤ c * d := by
    apply (div_le_iff₀ hd).mp
    simpa only [abs_div, abs_of_pos hd] using hx
  have hz' : -(N : ℝ) ≤ z ∧ (z : ℝ) ≤ N := by
    rw [abs_le] at hz
    constructor <;> linarith
  exact_mod_cast hz'

variable {n : Type*} [Fintype n]

/-- Positive definite forms bound each coordinate on a sublevel set.
Cauchy--Schwarz is applied to the inverse form and `H * v`. -/
theorem coordinate_sq_le [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef) (v : n → ℝ) (i : n) :
    (v i) ^ 2 ≤ H⁻¹ i i * (v ⬝ᵥ H *ᵥ v) := by
  classical
  have hv : H⁻¹ *ᵥ (H *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), one_mulVec]
  have h := hH.inv.star_dotProduct_mulVec_mul_le (Pi.single i 1) (H *ᵥ v)
  simpa [hv, sq, dotProduct_comm (H *ᵥ v) v] using h

/-- A positive ellipsoid contains finitely many vectors in a fixed denominator lattice. -/
theorem finite_grid_ellipsoid {H : Matrix n n ℝ} (hH : H.PosDef)
    {d : ℝ} (hd : 0 < d) (c : ℝ) :
    {v : n → ℝ | (∀ i, v i ∈ grid d) ∧ v ⬝ᵥ H *ᵥ v ≤ c}.Finite := by
  classical
  refine (Set.Finite.pi (fun i ↦ finite_grid_interval hd (|H⁻¹ i i * c| + 1))).subset ?_
  intro v hv i _
  refine ⟨hv.1 i, ?_⟩
  have h := (coordinate_sq_le hH v i).trans
    (mul_le_mul_of_nonneg_left hv.2 (hH.inv.diag_pos (i := i)).le)
  have habs : (v i) ^ 2 ≤ |H⁻¹ i i * c| := h.trans (le_abs_self _)
  nlinarith [sq_abs (v i), sq_nonneg (|v i| - 1 / 2)]

omit [Fintype n] in
/-- Diagonal bounds and positivity give finitely many symmetric Gram matrices. -/
theorem finite_gram_matrices [Finite n] {d : ℝ} (hd : 0 < d) (C : n → ℝ) :
    {G : Matrix n n ℝ | G.PosDef ∧ (∀ i, G i i ≤ C i) ∧
      ∀ i j, G i j ∈ grid d}.Finite := by
  classical
  let : Fintype n := Fintype.ofFinite n
  have hfinite := Set.Finite.pi (fun i : n ↦ Set.Finite.pi
    (fun j : n ↦ finite_grid_interval hd ((|C i| + 1) * (|C j| + 1) + 1)))
  refine hfinite.subset ?_
  intro G hG i _ j _
  refine ⟨hG.2.2 i j, ?_⟩
  have hcs := hG.1.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
  have hcs' : (G i j) ^ 2 ≤ G i i * G j j := by
    simpa [sq, mulVec, dotProduct, Pi.single_apply] using hcs
  have hi : G i i ≤ |C i| + 1 := (hG.2.1 i).trans (by linarith [le_abs_self (C i)])
  have hj : G j j ≤ |C j| + 1 := (hG.2.1 j).trans (by linarith [le_abs_self (C j)])
  have hb : (G i j) ^ 2 ≤ (|C i| + 1) * (|C j| + 1) :=
    hcs'.trans (mul_le_mul hi hj (hG.1.diag_pos (i := j)).le (by positivity))
  nlinarith [sq_abs (G i j), sq_nonneg (|G i j| - 1 / 2)]

/-- Vectorizing a skew matrix turns its negative trace contraction into a positive
Kronecker quadratic form. -/
theorem skew_trace_eq {H K : Matrix n n ℝ} (hH : Hᵀ = H) (hK : Kᵀ = -K) :
    vec K ⬝ᵥ (H ⊗ₖ H) *ᵥ vec K = -trace (H * K * H * K) := by
  rw [kronecker_mulVec_vec, hH, vec_dotProduct_vec, hK]
  simp only [neg_mul, trace_neg, mul_assoc]
  congr 1
  rw [trace_mul_comm K, mul_assoc, mul_assoc]

/-- The trace identity bounds the alternating block in a fixed lattice. -/
theorem finite_skew_trace_level {H : Matrix n n ℝ} (hH : H.PosDef)
    {d : ℝ} (hd : 0 < d) (c : ℝ) :
    {K : Matrix n n ℝ | Kᵀ = -K ∧ (∀ i j, K i j ∈ grid d) ∧
      -trace (H * K * H * K) = c}.Finite := by
  classical
  apply Set.Finite.of_finite_image
    (s := {K : Matrix n n ℝ | Kᵀ = -K ∧ (∀ i j, K i j ∈ grid d) ∧
      -trace (H * K * H * K) = c})
    (f := vec)
  · refine (finite_grid_ellipsoid (hH.kronecker hH) hd c).subset ?_
    rintro v ⟨K, hK, rfl⟩
    refine ⟨fun ij ↦ hK.2.1 ij.2 ij.1, ?_⟩
    rw [skew_trace_eq (by simpa using hH.isHermitian.eq) hK.1, hK.2.2]
  · exact vec_bijective.injective.injOn

/-- The trace square of the metric/skew quotient is invariant under congruence. -/
theorem trace_square_congruence [DecidableEq n] (g A P : Matrix n n ℝ)
    (hP : IsUnit P) :
    trace (((Pᵀ * g * P)⁻¹ * (Pᵀ * A * P)) ^ 2) = trace ((g⁻¹ * A) ^ 2) := by
  have hPt : IsUnit Pᵀ := (isUnit_iff_isUnit_det _).mpr (by simpa using hP.map detMonoidHom)
  have he : (Pᵀ * g * P)⁻¹ * (Pᵀ * A * P) = P⁻¹ * (g⁻¹ * A) * P := by
    simp only [Matrix.mul_inv_rev, mul_assoc]
    rw [← mul_assoc (Pᵀ)⁻¹ Pᵀ, nonsing_inv_mul Pᵀ ((isUnit_iff_isUnit_det _).mp hPt), one_mul]
  rw [he, sq, sq]
  simp only [mul_assoc]
  rw [← mul_assoc P P⁻¹, mul_nonsing_inv P ((isUnit_iff_isUnit_det _).mp hP), one_mul]
  rw [trace_mul_comm P⁻¹]
  simp only [mul_assoc]
  rw [mul_nonsing_inv P ((isUnit_iff_isUnit_det _).mp hP), mul_one]

/-- The symmetric Lorentz block in the orthogonal frame. -/
def metricBlock (s : ℝ) (G : Matrix n n ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  fromBlocks (of fun _ _ ↦ -s) 0 0 G

/-- The alternating block in the same frame; `h` is the canonical character. -/
def skewBlock (h : n → ℝ) (K : Matrix n n ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  fromBlocks 0 (of fun _ i ↦ h i / 2) (of fun i _ ↦ -h i / 2) K

/-- The inverse symmetric block, written without a block-inverse theorem. -/
def inverseMetricBlock [DecidableEq n] (s : ℝ) (G : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  fromBlocks (of fun _ _ ↦ -1 / s) 0 0 G⁻¹

/-- The displayed inverse really is the inverse metric. -/
theorem metricBlock_inv [DecidableEq n] {s : ℝ} (hs : s ≠ 0)
    {G : Matrix n n ℝ} (hG : G.PosDef) :
    (metricBlock s G)⁻¹ = inverseMetricBlock s G := by
  apply inv_eq_left_inv
  simp only [inverseMetricBlock, metricBlock, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]
  have he : (of fun _ _ : Unit ↦ -1 / s) * (of fun _ _ : Unit ↦ -s) =
      (1 : Matrix Unit Unit ℝ) := by
    ext i j
    simp [Matrix.mul_apply, hs]
  rw [he, fromBlocks_one]

/-- Trace of a two-by-two block matrix. -/
theorem trace_blocks (a : Matrix Unit Unit ℝ) (b : Matrix Unit n ℝ)
    (c : Matrix n Unit ℝ) (d : Matrix n n ℝ) :
    trace (fromBlocks a b c d) = trace a + trace d := by
  simp [trace, diag, Fintype.sum_sum_type]

/-- The trace identity isolates a positive quadratic constraint on the skew block. -/
theorem trace_block_square [DecidableEq n] {s : ℝ} (hs : s ≠ 0)
    {G : Matrix n n ℝ} (hG : G.PosDef) (h : n → ℝ) (K : Matrix n n ℝ) :
    trace (((metricBlock s G)⁻¹ * skewBlock h K) ^ 2) =
      (h ⬝ᵥ G⁻¹ *ᵥ h) / (2 * s) + trace (G⁻¹ * K * G⁻¹ * K) := by
  rw [metricBlock_inv hs hG]
  simp only [inverseMetricBlock, skewBlock, sq, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, trace_blocks, trace_add]
  simp only [Matrix.mul_assoc, ← add_assoc]
  congr 1
  simp only [trace, diag, Matrix.mul_apply, Fintype.sum_unique, of_apply,
    dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  ring_nf
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- All Euler matrices satisfying the diagonal, denominator and trace constraints. -/
def eulerMatrices [DecidableEq n] (s : ℝ) (h C : n → ℝ) (dG dK tau : ℝ) :
    Set (Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) :=
  {E | ∃ G K : Matrix n n ℝ, G.PosDef ∧ (∀ i, G i i ≤ C i) ∧
    (∀ i j, G i j ∈ grid dG) ∧ Kᵀ = -K ∧ (∀ i j, K i j ∈ grid dK) ∧
    trace (((metricBlock s G)⁻¹ * skewBlock h K) ^ 2) = tau ∧
    E = metricBlock s G + skewBlock h K}

/-- Finitely many symmetric and alternating blocks give finitely many Euler matrices. -/
theorem finite_eulerMatrices [DecidableEq n] {s dG dK : ℝ} (hs : s ≠ 0) (hdG : 0 < dG)
    (hdK : 0 < dK) (h C : n → ℝ) (tau : ℝ) :
    (eulerMatrices s h C dG dK tau).Finite := by
  classical
  let SG := {G : Matrix n n ℝ | G.PosDef ∧ (∀ i, G i i ≤ C i) ∧
    ∀ i j, G i j ∈ grid dG}
  let SK (G : Matrix n n ℝ) := {K : Matrix n n ℝ | Kᵀ = -K ∧
    (∀ i j, K i j ∈ grid dK) ∧
    -trace (G⁻¹ * K * G⁻¹ * K) = (h ⬝ᵥ G⁻¹ *ᵥ h) / (2 * s) - tau}
  have hSG : SG.Finite := finite_gram_matrices hdG C
  have hSK (G : Matrix n n ℝ) (hG : G ∈ SG) : (SK G).Finite :=
    finite_skew_trace_level hG.1.inv hdK _
  have hfin := hSG.biUnion (fun G hG ↦ (hSK G hG).image
    (fun K ↦ metricBlock s G + skewBlock h K))
  refine hfin.subset ?_
  rintro E ⟨G, K, hG, hdiag, hgridG, hskew, hgridK, htau, rfl⟩
  refine Set.mem_iUnion.mpr ⟨G, Set.mem_iUnion.mpr ⟨⟨hG, hdiag, hgridG⟩, ?_⟩⟩
  refine ⟨K, ⟨hskew, hgridK, ?_⟩, rfl⟩
  have ht := trace_block_square hs hG h K
  linarith

/-- The rank-two wall factors give the diagonal bound without bounding the plane index. -/
theorem facet_diagonal_bound {s x y I h t : ℝ} (hs : 0 < s)
    (hx : -s ≤ x ∧ x ≤ 1) (hy : -s ≤ y ∧ y ≤ 1) (hI : 1 ≤ I)
    (ht : s * t = h ^ 2 / 4 - x * y / I ^ 2) :
    t ≤ (h ^ 2 / 4 + s) / s := by
  have hxy : -s ≤ x * y := by
    by_cases hxp : 0 ≤ x
    · nlinarith [mul_nonneg hxp (by linarith : 0 ≤ y + s)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -x) (by linarith : 0 ≤ 1 - y)]
  have hIsq : 0 < I ^ 2 := by positivity
  have hdiv : -s ≤ x * y / I ^ 2 := by
    apply (le_div_iff₀ hIsq).mpr
    have hI2 : 1 ≤ I ^ 2 := by nlinarith
    nlinarith
  apply (le_div_iff₀ hs).mpr
  linarith

/-- Half-integral symmetric pairings have a uniform denominator after orthogonal projection. -/
theorem gram_entry_mem_grid (s : ℕ) (hs : 0 < s) (u v w : ℤ) :
    (u : ℝ) / 2 + (v : ℝ) * w / (4 * s) ∈ grid (4 * s) := by
  refine ⟨(2 * (s : ℤ)) * u + v * w, ?_⟩
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

/-- The canonical-character formula also gives a fixed denominator for the skew block. -/
theorem skew_entry_mem_grid (s : ℕ) (hs : 0 < s) (u r t h j : ℤ) :
    (u : ℝ) / 2 + ((r : ℝ) * j - (t : ℝ) * h) / (2 * s) ∈ grid (2 * s) := by
  refine ⟨(s : ℤ) * u + r * j - t * h, ?_⟩
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

/-- The determinant of a binary Gram form transforms by the square of the plane index. -/
theorem binary_gram_determinant (a c d u v w z : ℝ) :
    (a * u ^ 2 + 2 * c * u * v + d * v ^ 2) *
        (a * w ^ 2 + 2 * c * w * z + d * z ^ 2) -
      (a * u * w + c * (u * z + v * w) + d * v * z) ^ 2 =
      (u * z - v * w) ^ 2 * (a * d - c ^ 2) := by
  ring

/-- The raw wall data in a lifted two-plane. The geometric theorem supplies the two
factor vectors, their Euler perpendicularity and their moduli-dimension bounds.
The determinant identity itself is proved below, rather than included as a premise. -/
structure WallPlane (s h norm : ℝ) where
  mixed : ℝ
  diagonal : ℝ
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  index_ge_one : 1 ≤ |x₁ * y₂ - x₂ * y₁|
  x_bounds : -s ≤ -s * x₁ ^ 2 + 2 * mixed * x₁ * x₂ + diagonal * x₂ ^ 2 ∧
    -s * x₁ ^ 2 + 2 * mixed * x₁ * x₂ + diagonal * x₂ ^ 2 ≤ 1
  y_bounds : -s ≤ -s * y₁ ^ 2 + 2 * mixed * y₁ * y₂ + diagonal * y₂ ^ 2 ∧
    -s * y₁ ^ 2 + 2 * mixed * y₁ * y₂ + diagonal * y₂ ^ 2 ≤ 1
  perpendicular :
    (-s * x₁ * y₁ + mixed * (x₁ * y₂ + x₂ * y₁) + diagonal * x₂ * y₂) +
        (x₁ * y₂ - x₂ * y₁) * h / 2 = 0 ∨
    (-s * x₁ * y₁ + mixed * (x₁ * y₂ + x₂ * y₁) + diagonal * x₂ * y₂) -
        (x₁ * y₂ - x₂ * y₁) * h / 2 = 0
  projection : norm = diagonal + mixed ^ 2 / s

/-- The wall identity follows from the binary determinant and one ordered Euler vanishing. -/
theorem WallPlane.identity {s h norm : ℝ} (D : WallPlane s h norm) (hs : s ≠ 0) :
    s * norm = h ^ 2 / 4 -
      (-s * D.x₁ ^ 2 + 2 * D.mixed * D.x₁ * D.x₂ + D.diagonal * D.x₂ ^ 2) *
      (-s * D.y₁ ^ 2 + 2 * D.mixed * D.y₁ * D.y₂ + D.diagonal * D.y₂ ^ 2) /
      |D.x₁ * D.y₂ - D.x₂ * D.y₁| ^ 2 := by
  let qx := -s * D.x₁ ^ 2 + 2 * D.mixed * D.x₁ * D.x₂ + D.diagonal * D.x₂ ^ 2
  let qy := -s * D.y₁ ^ 2 + 2 * D.mixed * D.y₁ * D.y₂ + D.diagonal * D.y₂ ^ 2
  let cross := -s * D.x₁ * D.y₁ + D.mixed * (D.x₁ * D.y₂ + D.x₂ * D.y₁) +
    D.diagonal * D.x₂ * D.y₂
  let I := D.x₁ * D.y₂ - D.x₂ * D.y₁
  have hdet : qx * qy - cross ^ 2 = I ^ 2 * (-s * D.diagonal - D.mixed ^ 2) :=
    binary_gram_determinant (-s) D.mixed D.diagonal D.x₁ D.x₂ D.y₁ D.y₂
  have hcross : cross ^ 2 = I ^ 2 * h ^ 2 / 4 := by
    have hp := D.perpendicular
    change cross + I * h / 2 = 0 ∨ cross - I * h / 2 = 0 at hp
    rcases hp with hp | hp
    · have he : cross = -(I * h / 2) := by linarith
      rw [he]
      ring
    · have he : cross = I * h / 2 := by linarith
      rw [he]
      ring
  have hproj : -s * D.diagonal - D.mixed ^ 2 = -s * norm := by
    calc
      _ = -s * (D.diagonal + D.mixed ^ 2 / s) := by field_simp; ring
      _ = -s * norm := congrArg (fun r : ℝ ↦ -s * r) D.projection.symm
  rw [hproj, hcross] at hdet
  have hI : I ≠ 0 := by
    intro hz
    have := D.index_ge_one
    change 1 ≤ |I| at this
    norm_num [hz] at this
  change s * norm = h ^ 2 / 4 - qx * qy / |I| ^ 2
  rw [sq_abs]
  have hdiv : qx * qy / I ^ 2 = h ^ 2 / 4 - s * norm := by
    apply (div_eq_iff (pow_ne_zero 2 hI)).mpr
    nlinarith [hdet]
  linarith

/-- The raw geometric wall data imply the required diagonal estimate. -/
theorem WallPlane.diagonal_bound {s h norm : ℝ} (D : WallPlane s h norm) (hs : 0 < s) :
    norm ≤ (h ^ 2 / 4 + s) / s :=
  facet_diagonal_bound hs D.x_bounds D.y_bounds D.index_ge_one (D.identity hs.ne')

end DegreeTransferMatrices
