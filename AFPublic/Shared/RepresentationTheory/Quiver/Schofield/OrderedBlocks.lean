/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart

/-!
# Ordered incidence block equations

The intertwining equation across two invertible upper-right blocks
recovers the dependent blocks of the arrow matrices.
-/

public section

namespace Quiver.RepSpace

open Matrix

local notation "F" => Fin

/-- Recover the blocks determined by the ordered incidence equation. -/
theorem ordered_blocks {k : Type} [Field k] {a b c d e f : ℕ}
    (M : Matrix (F b) (F b) k) (N : Matrix (F e) (F e) k) (hm : M.det ≠ 0) (hn : N.det ≠ 0)
    (A : Matrix (F d ⊕ F e) (F a ⊕ F b) k) (B : Matrix (F e ⊕ F f) (F b ⊕ F c) k)
    (Y : Matrix (F d ⊕ F e) (F b ⊕ F c) k) :
    let H : Matrix (F b ⊕ F c) (F a ⊕ F b) k := fromBlocks 0 M 0 0
    let J : Matrix (F e ⊕ F f) (F d ⊕ F e) k := fromBlocks 0 N 0 0
    let A' := A + Y * H
    let B' := B - J * Y
    J * A' = B * H →
      A.toBlocks₂₁ = 0 ∧ B.toBlocks₂₁ = 0 ∧
      Y = fromBlocks ((A'.toBlocks₁₂ - A.toBlocks₁₂) * M⁻¹) Y.toBlocks₁₂
        (N⁻¹ * B.toBlocks₁₁ - A.toBlocks₂₂ * M⁻¹) (N⁻¹ * (B.toBlocks₁₂ - B'.toBlocks₁₂)) ∧
      A' = fromBlocks A.toBlocks₁₁ A'.toBlocks₁₂ 0 (N⁻¹ * B.toBlocks₁₁ * M) ∧
      B' = fromBlocks (N * A.toBlocks₂₂ * M⁻¹) B'.toBlocks₁₂ 0 B.toBlocks₂₂ := by
  intro H J A' B' h
  have hm' := isUnit_iff_ne_zero.mpr hm
  have hn' := isUnit_iff_ne_zero.mpr hn
  have hright {I K : Type} (X : Matrix (I ⊕ K) (F b ⊕ F c) k) :
      X * H = fromBlocks 0 (X.toBlocks₁₁ * M) 0 (X.toBlocks₂₁ * M) := by
    change X * fromBlocks 0 M 0 0 = _
    conv_lhs => rw [← X.fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  have hleft {I K : Type} (X : Matrix (F d ⊕ F e) (I ⊕ K) k) :
      J * X = fromBlocks (N * X.toBlocks₂₁) (N * X.toBlocks₂₂) 0 0 := by
    change fromBlocks 0 N 0 0 * X = _
    conv_lhs => rw [← X.fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  have hA : A' = fromBlocks A.toBlocks₁₁ (A.toBlocks₁₂ + Y.toBlocks₁₁ * M)
      A.toBlocks₂₁ (A.toBlocks₂₂ + Y.toBlocks₂₁ * M) := by
    change A + Y * H = _
    rw [hright]
    conv_lhs => rw [← A.fromBlocks_toBlocks]
    simp [fromBlocks_add]
  have hB : B' = fromBlocks (B.toBlocks₁₁ - N * Y.toBlocks₂₁)
      (B.toBlocks₁₂ - N * Y.toBlocks₂₂) B.toBlocks₂₁ B.toBlocks₂₂ := by
    change B - J * Y = _
    rw [hleft, sub_eq_add_neg, fromBlocks_neg]
    conv_lhs => rw [← B.fromBlocks_toBlocks]
    simp [fromBlocks_add, sub_eq_add_neg]
  have hAb := ext_iff_blocks.mp hA
  have hBb := ext_iff_blocks.mp hB
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at hAb hBb
  obtain ⟨hA11, hA12, hA21, hA22⟩ := hAb
  obtain ⟨hB11, hB12, hB21, hB22⟩ := hBb
  rw [hleft, hright] at h
  obtain ⟨h21, h22, -, hB0⟩ := fromBlocks_inj.mp h
  have hA'21 : A'.toBlocks₂₁ = 0 := by
    have he := congrArg (fun Z ↦ N⁻¹ * Z) h21
    simpa only [nonsing_inv_mul_cancel_left N _ hn', Matrix.mul_zero] using he
  have hB0' : B.toBlocks₂₁ = 0 := by
    have he := congrArg (fun Z ↦ Z * M⁻¹) hB0.symm
    simpa only [mul_nonsing_inv_cancel_right M _ hm', Matrix.zero_mul] using he
  have hA'22 : A'.toBlocks₂₂ = N⁻¹ * B.toBlocks₁₁ * M := by
    calc
      A'.toBlocks₂₂ = N⁻¹ * (N * A'.toBlocks₂₂) := (nonsing_inv_mul_cancel_left N _ hn').symm
      _ = N⁻¹ * B.toBlocks₁₁ * M := by rw [h22, Matrix.mul_assoc]
  have hY11 : Y.toBlocks₁₁ = (A'.toBlocks₁₂ - A.toBlocks₁₂) * M⁻¹ := by
    rw [hA12, add_sub_cancel_left, mul_nonsing_inv_cancel_right M _ hm']
  have hY21 : Y.toBlocks₂₁ = N⁻¹ * B.toBlocks₁₁ - A.toBlocks₂₂ * M⁻¹ := by
    calc
      Y.toBlocks₂₁ = (A'.toBlocks₂₂ - A.toBlocks₂₂) * M⁻¹ := by
        rw [hA22, add_sub_cancel_left, mul_nonsing_inv_cancel_right M _ hm']
      _ = _ := by rw [hA'22, Matrix.sub_mul, mul_nonsing_inv_cancel_right M _ hm']
  have hY22 : Y.toBlocks₂₂ = N⁻¹ * (B.toBlocks₁₂ - B'.toBlocks₁₂) := by
    rw [hB12, sub_sub_cancel, nonsing_inv_mul_cancel_left N _ hn']
  have hB'11 : B'.toBlocks₁₁ = N * A.toBlocks₂₂ * M⁻¹ := by
    rw [hB11, hY21, Matrix.mul_sub, mul_nonsing_inv_cancel_left N _ hn',
      sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨hA21.symm.trans hA'21, hB0', ?_, ?_, ?_⟩
  · conv_lhs => rw [← Y.fromBlocks_toBlocks]
    rw [hY11, hY21, hY22]
  · conv_lhs => rw [← A'.fromBlocks_toBlocks]
    rw [hA11, hA'21, hA'22]
  · conv_lhs => rw [← B'.fromBlocks_toBlocks]
    rw [hB'11, hB21, hB0', hB22]

end Quiver.RepSpace
