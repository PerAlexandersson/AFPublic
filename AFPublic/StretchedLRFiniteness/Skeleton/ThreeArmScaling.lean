/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmRestriction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Diagonal gauges on the three-arm slice -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ArmSlice

open LittlewoodRichardson MatrixPair Quiver.RepSpace MvPolynomial

variable {W : ℕ} {a : ThreeArm W → ℕ} {θ : ThreeArm W → ℤ}
  {P : MvPolynomial (RepVar a) ℂ}

private def diag (i : ℕ) (s : ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun j => if j.val = i then s else 1

private theorem det_diag (i : ℕ) (s : ℂ) (m : ℕ) :
    (diag i s m).det = if i < m then s else 1 := by
  rw [diag, Matrix.det_diagonal]
  by_cases hi : i < m
  · rw [ite_eq_left hi, Finset.prod_eq_single_of_mem (⟨i, hi⟩ : Fin m) (Finset.mem_univ _)]
    · simp
    intro j _ hj
    exact ite_eq_right (fun he => hj (Fin.ext he))
  rw [ite_eq_right hi]
  exact Finset.prod_eq_one fun j _ => ite_eq_right (by lia)

private theorem diag_prefix (i : ℕ) (s : ℂ) (m n : ℕ) :
    prefixId m n * diag i s n = diag i s m * prefixId m n := by
  ext j k
  rw [diag, diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [prefixId, Matrix.of_apply]
  by_cases he : j.val = k.val <;> simp [he]

private theorem eval_scale (hP : P ∈ semiInvariants ℂ a θ)
    (g : Fin 3) (i : ℕ) {s : ℂ} (hs : s ≠ 0)
    (L : Matrix (Fin (a (.inr ()))) (Fin (a (.inr ()))) ℂ) (hl : L.det ≠ 0)
    {Z Z' : Frames (a (.inr ())) ℂ}
    (hz : ∀ h, Z h * diag i (if h = g then s else 1) _ = L * Z' h) :
    eval (coords a Z') P =
      (s ^ armPower a θ g i * L.det ^ θ (.inr ())) * eval (coords a Z) P := by
  let U := fun h : Fin 3 => fun _ : ℕ => diag i (if h = g then s else 1)
  have hu (h : Fin 3) (j m : ℕ) : (U h j m).det ≠ 0 := by
    simp only [U, det_diag]
    split_ifs <;> simp [hs]
  rw [eval_frames_of_lift hP U L hu hl (fun _ _ _ _ => diag_prefix ..)
    (fun _ _ _ => diag_prefix ..) hz]
  congr 2
  rw [Finset.prod_eq_single_of_mem g (Finset.mem_univ _)]
  · unfold armPower
    have he (f : Fin W → ℤ) (t : Finset (Fin W)) :
        s ^ (∑ j ∈ t, f j) = ∏ j ∈ t, s ^ f j := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ hs, ih]
    rw [he]
    apply Finset.prod_congr rfl
    intro j _
    simp only [U, det_diag, ite_true]
    split <;> simp
  intro h _ hne
  simp [U, det_diag, hne]

private theorem eval_column (hP : P ∈ semiInvariants ℂ a θ)
    (g : Fin 3) (i : Fin (a (.inr ()))) (c : Col (a (.inr ())))
    (z : Var (a (.inr ())) → ℂ)
    (h : ∀ h, frames z h * diag i (if h = g then 2 else 1) _ =
      frames (doubleColumn c z) h) :
    eval (doubleColumn c z) (restrict a P) =
      2 ^ armPower a θ g i * eval z (restrict a P) := by
  rw [eval_restrict, eval_restrict, eval_scale hP g i (s := 2) (by norm_num)
    1 (by simp) (fun j => (h j).trans (Matrix.one_mul _).symm)]
  simp

theorem eval_left (hP : P ∈ semiInvariants ℂ a θ)
    (i : Fin (a (.inr ()))) (z : Var (a (.inr ())) → ℂ) :
    eval (doubleColumn (left i) z) (restrict a P) =
      2 ^ armPower a θ 0 i * eval z (restrict a P) := by
  apply eval_column hP
  intro h
  ext j k
  rw [diag, Matrix.mul_diagonal]
  fin_cases h <;> simp [frames, doubleColumn, entry, left, right, Fin.ext_iff, mul_comm]

theorem eval_right (hP : P ∈ semiInvariants ℂ a θ)
    (i : Fin (a (.inr ()))) (z : Var (a (.inr ())) → ℂ) :
    eval (doubleColumn (right i) z) (restrict a P) =
      2 ^ armPower a θ 1 i * eval z (restrict a P) := by
  apply eval_column hP
  intro h
  ext j k
  rw [diag, Matrix.mul_diagonal]
  fin_cases h <;> simp [frames, doubleColumn, entry, left, right, Fin.ext_iff, mul_comm]

theorem eval_row (hP : P ∈ semiInvariants ℂ a θ)
    (i : Fin (a (.inr ()))) (z : Var (a (.inr ())) → ℂ) :
    eval (doubleRow i z) (restrict a P) =
      2 ^ (-θ (.inr ()) - armPower a θ 2 i.rev) * eval z (restrict a P) := by
  let L := diag i (2 : ℂ)⁻¹ (a (.inr ()))
  have hl : L.det = (2 : ℂ)⁻¹ := by simp [L, det_diag]
  have hz (h : Fin 3) : frames z h * diag i.rev (if h = 2 then (2 : ℂ)⁻¹ else 1) _ =
      L * frames (doubleRow i z) h := by
    ext j k
    unfold L diag
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases h
    · simp [frames, doubleRow, entry, Fin.ext_iff]
      split <;> ring
    · simp [frames, doubleRow, entry, Fin.ext_iff]
      split <;> ring
    have he : k.val = i.rev.val ↔ k.rev.val = i.val := by
      rw [← Fin.ext_iff, ← Fin.ext_iff]
      exact ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩
    simp only [he]
    by_cases hj : j = k.rev <;> simp [frames, hj]
  rw [eval_restrict, eval_restrict, eval_scale hP 2 i.rev (s := (2 : ℂ)⁻¹)
    (by norm_num) L (by rw [hl]; norm_num) hz, hl, inv_zpow, inv_zpow,
    zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_neg, div_eq_mul_inv, mul_comm _ ((2 ^ _)⁻¹)]

/-- Every monomial of the actual polynomial restriction has the
prescribed torus weight. No rank monotonicity is required. -/
theorem weight (C : ThreeArmShapeCertificate a θ) {n : ℕ}
    (hP : P ∈ semiInvariants ℂ a (n • θ))
    {d : Var (a (.inr ())) →₀ ℕ} (hd : (restrict a P).coeff d ≠ 0) :
    Weight d (C.shape 0 W) (C.shape 1 W) C.nu n :=
  C.matrixWeight (eval_left hP) (eval_right hP) (eval_row hP) hd

end StretchedLRFiniteness.Skeleton.ArmSlice
