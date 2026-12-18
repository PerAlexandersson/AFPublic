/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMonotone
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.WeightedColumnSumDiagram
import Mathlib.Tactic

/-! # Explicit certificates for two monotone dimension vectors -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open YoungDiagram Quiver.RepSpace

/-- Arm monotonicity extends to the centre and the constant tail beyond it. -/
theorem armRank_monotone_of_threeArmArmMonotone {W : ℕ} {a : ThreeArm W → ℕ}
    (ha : ThreeArmArmMonotone a) (h : Fin 3) : Monotone (armRank a h) := by
  intro i j hij
  by_cases hj : j < W
  · have hi : i < W := by lia
    simpa only [armRank, dite_eq_left hi, dite_eq_left hj] using
      (ha h).1 (show (⟨i, hi⟩ : Fin W) ≤ ⟨j, hj⟩ from hij)
  · by_cases hi : i < W
    · simpa only [armRank, dite_eq_left hi, dite_eq_right hj] using (ha h).2 ⟨i, hi⟩
    · simp only [armRank, dite_eq_right hi, dite_eq_right hj, le_refl]

/-- All extended arm ranks lie below the central rank. -/
theorem armRank_le_center_of_threeArmArmMonotone {W : ℕ} {a : ThreeArm W → ℕ}
    (ha : ThreeArmArmMonotone a) (h : Fin 3) (j : ℕ) : armRank a h j ≤ a (.inr ()) := by
  by_cases hj : j < W
  · simpa only [armRank, dite_eq_left hj] using (ha h).2 ⟨j, hj⟩
  · simp only [armRank, dite_eq_right hj, le_refl]

/-- The nonnegative number of new columns at each successive arm arrow. -/
@[expose]
def monotoneArmDelta {W : ℕ} (b : ThreeArm W → ℕ) (h : Fin 3) (j : ℕ) : ℕ :=
  armRank b h (j + 1) - armRank b h j

/-- The total number of added columns telescopes, without signed truncation. -/
theorem sum_monotoneArmDelta {W : ℕ} {b : ThreeArm W → ℕ}
    (hb : ThreeArmArmMonotone b) (h : Fin 3) (n : ℕ) :
    (∑ j ∈ Finset.range n, monotoneArmDelta b h j) + armRank b h 0 = armRank b h n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hh := armRank_monotone_of_threeArmArmMonotone hb h (Nat.le_succ n)
    dsimp only [monotoneArmDelta] at ih ⊢
    lia

/-- The arm Euler character is precisely the nonnegative target-rank difference. -/
theorem armWeight_eq_monotoneArmDelta {W : ℕ} {b : ThreeArm W → ℕ}
    (hb : ThreeArmArmMonotone b) (h : Fin 3) (j : ℕ) (hj : j < W) :
    armWeight (eulerWeightRight b) h j = (monotoneArmDelta b h j : ℤ) := by
  have hm := armRank_monotone_of_threeArmArmMonotone hb h (Nat.le_succ j)
  rw [armWeight, dite_eq_left hj, threeArm_eulerWeightRight_arm,
    monotoneArmDelta, Nat.cast_sub hm]
  simp only [armRank, threeArmSuccessor, dite_eq_left hj]
  split_ifs <;> rfl

/-- The centre has the negative central target rank as its character. -/
theorem threeArm_eulerWeightRight_center {W : ℕ} (b : ThreeArm W → ℕ) :
    eulerWeightRight b (.inr ()) = -(b (.inr ()) : ℤ) := by
  have hc (v : ThreeArm W) : Fintype.card (Sum.inr () ⟶ v) = 0 := by
    have : IsEmpty (Sum.inr () ⟶ v) := ⟨fun e ↦ e.down.elim⟩
    exact Fintype.card_of_isEmpty
  simp only [eulerWeightRight_apply, hc, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero]

/-- All local arm constraints follow from the explicit nonnegative column sums. -/
@[expose]
def monotoneArmCertificate {W : ℕ} (a b : ThreeArm W → ℕ)
    (ha : ThreeArmArmMonotone a) (hb : ThreeArmArmMonotone b) (h : Fin 3) :
    ArmShapeCertificate (armRank a h) (armWeight (eulerWeightRight b) h) W := by
  let C := weightedColumnSumArmCertificate (armRank a h) (monotoneArmDelta b h) (a (.inr ())) W
    (fun j _ ↦ armRank_le_center_of_threeArmArmMonotone ha h j)
    (fun i j hij _ ↦ armRank_monotone_of_threeArmArmMonotone ha h hij)
  exact
    { shape := C.shape
      initial := C.initial
      source_bound := C.source_bound
      target_bound := C.target_bound
      local_weight := fun j hj i hi ↦ by
        rw [armWeight_eq_monotoneArmDelta hb h j hj]
        exact C.local_weight j hj i hi }

/-- The full shape certificate, constructed at every pair of monotone dimensions,
including empty arms, zero ranks, and repeated adjacent target dimensions. -/
@[expose]
def monotoneThreeArmCertificate {W : ℕ} (a b : ThreeArm W → ℕ)
    (ha : ThreeArmArmMonotone a) (hb : ThreeArmArmMonotone b) :
    ThreeArmShapeCertificate a (eulerWeightRight b) where
  shape h := (monotoneArmCertificate a b ha hb h).shape
  initial h := (monotoneArmCertificate a b ha hb h).initial
  source_bound h := (monotoneArmCertificate a b ha hb h).source_bound
  target_bound h := (monotoneArmCertificate a b ha hb h).target_bound
  local_weight h := (monotoneArmCertificate a b ha hb h).local_weight
  nu := rectangleComplement (a (.inr ())) (b (.inr ()))
    ((monotoneArmCertificate a b ha hb 2).shape W)
  complement := by
    let D := (monotoneArmCertificate a b ha hb 2).shape W
    have hD : D.colLen 0 ≤ a (.inr ()) := by
      simpa only [armRank_center] using
        (monotoneArmCertificate a b ha hb 2).incoming_bound (le_refl W)
    have hw : D.rowLen 0 ≤ ∑ j ∈ Finset.range W, monotoneArmDelta b 2 j :=
      rowLen_weightedColumnSumDiagram_le (armRank a 2) (monotoneArmDelta b 2)
        (a (.inr ())) W 0 (fun j _ ↦ armRank_le_center_of_threeArmArmMonotone ha 2 j)
    have hs := sum_monotoneArmDelta hb 2 W
    rw [armRank_center] at hs
    have hL : D.rowLen 0 ≤ b (.inr ()) := by lia
    simpa only [threeArm_eulerWeightRight_center, neg_neg] using
      rectangleComplementCertificate (a (.inr ())) (b (.inr ())) D hD hL

end StretchedLRFiniteness.Skeleton
