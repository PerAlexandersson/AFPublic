/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DegreeTransferProofMatrices
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # Positivity of the spatial Gram block -/

@[expose] public section

noncomputable section

namespace DegreeTransferLorentz

open Matrix DegreeTransferMatrices

variable {n : Type*} [Fintype n]

/-- The restriction to the kernel of one linear functional is positive definite.
For the three-arm lattice the functional is the central coordinate. -/
def HasPositiveHyperplane (g : Matrix n n ℝ) : Prop :=
  ∃ l : (n → ℝ) →ₗ[ℝ] ℝ, ∀ x : n → ℝ, x ≠ 0 → l x = 0 → 0 < x ⬝ᵥ g *ᵥ x

/-- Positive hyperplanes pull back through an invertible change of basis. -/
theorem HasPositiveHyperplane.congruence [DecidableEq n] {g : Matrix n n ℝ}
    (hg : HasPositiveHyperplane g) (P : Matrix n n ℝ) (hP : IsUnit P) :
    HasPositiveHyperplane (Pᵀ * g * P) := by
  obtain ⟨l, hl⟩ := hg
  refine ⟨l.comp P.mulVecLin, fun x hx hlx ↦ ?_⟩
  have hPx : P *ᵥ x ≠ 0 := by
    intro hz
    have hi := congrArg (fun y ↦ P⁻¹ *ᵥ y) hz
    rw [mulVec_mulVec, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP),
      one_mulVec, mulVec_zero] at hi
    exact hx hi
  have hp := hl (P *ᵥ x) hPx hlx
  simpa only [← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm (g *ᵥ (P *ᵥ x)) (P *ᵥ x)] using hp

/-- An elementary form of the Lorentz complement argument. We adjust the negative
coordinate to enter the positive hyperplane while retaining a nonzero spatial vector. -/
theorem spatial_pos_of_positive_kernel {s : ℝ} (hs : 0 < s) (G : Matrix n n ℝ)
    (l : (ℝ × (n → ℝ)) →ₗ[ℝ] ℝ)
    (hpos : ∀ z : ℝ × (n → ℝ), z ≠ 0 → l z = 0 →
      0 < -s * z.1 ^ 2 + z.2 ⬝ᵥ G *ᵥ z.2) :
    ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ G *ᵥ v := by
  have hc : l (1, 0) ≠ 0 := by
    intro hc
    have hp := hpos (1, 0) (by simp) hc
    simp only [one_pow, dotProduct_zero, mulVec_zero, add_zero] at hp
    linarith
  intro v hv
  let t := -(l (0, v)) / l (1, 0)
  have hlt : l (t, v) = 0 := by
    have he : (t, v) = t • ((1, 0) : ℝ × (n → ℝ)) + (0, v) := by ext <;> simp
    rw [he, map_add, map_smul]
    dsimp [t]
    field_simp
    ring
  have hp := hpos (t, v) (fun hz ↦ hv (congrArg Prod.snd hz)) hlt
  nlinarith [mul_nonneg hs.le (sq_nonneg t)]

/-- Joining the negative coordinate with the spatial coordinates, linearly. -/
def joinCoordinates : (ℝ × (n → ℝ)) →ₗ[ℝ] ((Unit ⊕ n) → ℝ) where
  toFun z := Sum.elim (fun _ ↦ z.1) z.2
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' c z := by ext i; cases i <;> rfl

/-- The displayed block quadratic form is exactly the expected Lorentz expression. -/
theorem metricBlock_quadratic (s : ℝ) (G : Matrix n n ℝ) (z : ℝ × (n → ℝ)) :
    joinCoordinates z ⬝ᵥ (metricBlock s G) *ᵥ joinCoordinates z =
      -s * z.1 ^ 2 + z.2 ⬝ᵥ G *ᵥ z.2 := by
  simp [joinCoordinates, metricBlock, dotProduct, mulVec, Fintype.sum_sum_type, sq]
  ring

/-- A symmetric Lorentz block with a positive hyperplane has positive spatial block. -/
theorem positive_spatial_block {s : ℝ} (hs : 0 < s) {G : Matrix n n ℝ}
    (hG : (metricBlock s G).IsHermitian)
    (hpos : HasPositiveHyperplane (metricBlock s G)) : G.PosDef := by
  have hsym : G.IsHermitian := by
    have hh := hG.submatrix Sum.inr
    have he : (metricBlock s G).submatrix Sum.inr Sum.inr = G := by ext i j; rfl
    rwa [he] at hh
  obtain ⟨l, hl⟩ := hpos
  apply PosDef.of_dotProduct_mulVec_pos hsym
  intro v hv
  simp only [star_trivial]
  apply spatial_pos_of_positive_kernel hs G (l.comp joinCoordinates) ?_ v hv
  intro z hz hlz
  have hjoin : joinCoordinates z ≠ 0 := by
    intro he
    apply hz
    apply Prod.ext
    · exact congrFun he (.inl ())
    · exact funext fun i ↦ congrFun he (.inr i)
  have hp := hl (joinCoordinates z) hjoin hlz
  rwa [metricBlock_quadratic] at hp

/-- The actual moving-frame Gram positivity follows from fixed metric data. This
removes `positive_gram` as an independent marking assumption when a positive slice is known. -/
theorem positive_gram [DecidableEq n] {g : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ}
    (hg : g.IsHermitian) (hpos : HasPositiveHyperplane g)
    (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (hP : IsUnit P)
    {s : ℝ} (hs : 0 < s) {G : Matrix n n ℝ}
    (hframe : Pᵀ * g * P = metricBlock s G) : G.PosDef := by
  apply positive_spatial_block hs
  · have hh := isHermitian_conjTranspose_mul_mul P hg
    simpa only [conjTranspose_eq_transpose_of_trivial, hframe] using hh
  · simpa only [hframe] using hpos.congruence P hP

/-- Alternation of the spatial block follows from alternation of the fixed vertex
form and the congruence, independently of invertibility of the frame. -/
theorem skew_spatial_block {A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ}
    (hA : Aᵀ = -A) (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)
    {h : n → ℝ} {K : Matrix n n ℝ} (hframe : Pᵀ * A * P = skewBlock h K) : Kᵀ = -K := by
  have he : (skewBlock h K)ᵀ = -(skewBlock h K) := by
    rw [← hframe]
    simp only [transpose_mul, transpose_transpose, hA, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  ext i j
  exact congrFun (congrFun he (.inr i)) (.inr j)

end DegreeTransferLorentz
