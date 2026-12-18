/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ColumnSumDiagram
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm

/-! # The explicit standard-pair Cauchy certificate -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

set_option backward.isDefEq.respectTransparency.types false

open Quiver.RepSpace LittlewoodRichardson YoungDiagram

namespace LRTriple.FitsRectangle

/-- The standard rank sequence stays increasing when extended constantly past the center. -/
theorem standardArmRank_monotone (T : LRTriple)
    (hT : T.FitsRectangle) (h : Fin 3) :
    Monotone (armRank T.standardPair.source h) := by
  intro i j hij
  obtain ⟨hm, hb⟩ := hT.source_monotone h
  simp only [armRank]
  split_ifs with hi hj
  · exact hm (show (⟨i, hi⟩ : Fin T.standardPair.width) ≤ ⟨j, hj⟩ from hij)
  · exact hb ⟨i, hi⟩
  · lia
  · exact le_rfl

/-- Every noncentral standard rank fits the central space. -/
theorem standardArmRank_bound (T : LRTriple)
    (hT : T.FitsRectangle) (h : Fin 3) (j : ℕ)
    (hj : j < T.standardPair.width) :
    armRank T.standardPair.source h j ≤ T.nu.colLen 0 := by
  have hb := (hT.source_monotone h).2 ⟨j, hj⟩
  change T.standardPair.source (.inl (h, ⟨j, hj⟩)) ≤ T.nu.colLen 0 at hb
  rw [armRank, dite_eq_left hj]
  exact hb

/-- Adding the increasing columns along one standard arm gives all its arrow shapes. -/
@[expose]
def standardArmCertificate (T : LRTriple)
    (hT : T.FitsRectangle) (h : Fin 3) :
    ArmShapeCertificate (armRank T.standardPair.source h)
      (armWeight (eulerWeightRight T.standardPair.target) h) T.standardPair.width :=
  columnSumArmCertificate _ _ (T.nu.colLen 0) T.standardPair.width
    (standardArmRank_bound T hT h)
    (fun _ _ hij _ ↦ standardArmRank_monotone T hT h hij)
    (fun j hj ↦ by simp only [armWeight, dite_eq_left hj, standardPair_weight_arm])

private theorem standardArmCertificate_terminal_zero (T : LRTriple)
    (hT : T.FitsRectangle) :
    (standardArmCertificate T hT 0).shape T.standardPair.width = T.lam := by
  apply rowLen_injective
  funext i
  change (columnSumDiagram _ _ _).rowLen i = _
  rw [rowLen_columnSumDiagram _ _ _ _ (standardArmRank_bound T hT 0)]
  trans ∑ j ∈ Finset.range T.standardPair.width,
    if i < T.lam.colLen (T.standardPair.width - 1 - j) then 1 else 0
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < T.nu.rowLen 0 := Finset.mem_range.mp hj
    simp [armRank, LRTriple.standardPair, hj']
  · exact sum_reverse_columnIndicators T.lam _ i
      hT.lamWidth

private theorem standardArmCertificate_terminal_one (T : LRTriple)
    (hT : T.FitsRectangle) :
    (standardArmCertificate T hT 1).shape T.standardPair.width = T.mu := by
  apply rowLen_injective
  funext i
  change (columnSumDiagram _ _ _).rowLen i = _
  rw [rowLen_columnSumDiagram _ _ _ _ (standardArmRank_bound T hT 1)]
  trans ∑ j ∈ Finset.range T.standardPair.width,
    if i < T.mu.colLen (T.standardPair.width - 1 - j) then 1 else 0
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < T.nu.rowLen 0 := Finset.mem_range.mp hj
    simp [armRank, LRTriple.standardPair, hj']
  · exact sum_reverse_columnIndicators T.mu _ i hT.muWidth

private theorem standardArmCertificate_terminal_two_row (T : LRTriple)
    (hT : T.FitsRectangle) (i : ℕ) (hi : i < T.nu.colLen 0) :
    ((standardArmCertificate T hT 2).shape T.standardPair.width).rowLen i =
      T.nu.rowLen 0 - T.nu.rowLen (T.nu.colLen 0 - 1 - i) := by
  change (columnSumDiagram _ _ _).rowLen i = _
  rw [rowLen_columnSumDiagram _ _ _ _ (standardArmRank_bound T hT 2)]
  trans ∑ j ∈ Finset.range T.standardPair.width,
    if i < T.nu.colLen 0 - T.nu.colLen j then 1 else 0
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < T.nu.rowLen 0 := Finset.mem_range.mp hj
    simp [armRank, LRTriple.standardPair, hj']
  · exact sum_complement_columnIndicators T.nu _ _ i hi

/-- The arrow partitions of the standard pair are obtained by adding its columns.
The rectangle bounds suffice even when the unit coefficient vanishes. -/
@[expose]
def standardPair_shapeCertificate (T : LRTriple)
    (hT : T.FitsRectangle) :
    ThreeArmShapeCertificate T.standardPair.source (eulerWeightRight T.standardPair.target) where
  shape h := (standardArmCertificate T hT h).shape
  initial h := (standardArmCertificate T hT h).initial
  source_bound h := (standardArmCertificate T hT h).source_bound
  target_bound h := (standardArmCertificate T hT h).target_bound
  local_weight h := (standardArmCertificate T hT h).local_weight
  nu := T.nu
  complement := by
    refine ⟨?_, le_rfl, ?_⟩
    · simpa only [armRank_center] using
        (standardArmCertificate T hT 2).incoming_bound (j := T.standardPair.width) le_rfl
    · intro i hi
      change i < T.nu.colLen 0 at hi
      change (T.nu.rowLen i : ℤ) =
        -(eulerWeightRight T.standardPair.target (.inr ())) -
          ((standardArmCertificate T hT 2).shape T.standardPair.width).rowLen
            (T.nu.colLen 0 - 1 - i)
      rw [standardPair_weight_center, neg_neg,
        standardArmCertificate_terminal_two_row T hT (T.nu.colLen 0 - 1 - i) (by lia)]
      have hr : T.nu.colLen 0 - 1 - (T.nu.colLen 0 - 1 - i) = i := by lia
      rw [hr, Nat.cast_sub (T.nu.rowLen_anti 0 i (Nat.zero_le _))]
      ring

/-- The certificate retains the given initial triple exactly. -/
theorem standardPair_shapeCertificate_toTriple (T : LRTriple)
    (hT : T.FitsRectangle) :
    (standardPair_shapeCertificate T hT).toTriple = T := by
  change LRTriple.mk ((standardArmCertificate T hT 0).shape T.standardPair.width)
    ((standardArmCertificate T hT 1).shape T.standardPair.width) T.nu = T
  rw [standardArmCertificate_terminal_zero, standardArmCertificate_terminal_one]

end LRTriple.FitsRectangle

/-- The standard rank sequence stays increasing when extended constantly past the center. -/
theorem standardArmRank_monotone (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) (h : Fin 3) :
    Monotone (armRank T.standardPair.source h) :=
  LRTriple.FitsRectangle.standardArmRank_monotone T (T.fitsRectangle_of_pos hT) h

/-- Every noncentral standard rank fits the central space. -/
theorem standardArmRank_bound (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) (h : Fin 3) (j : ℕ)
    (hj : j < T.standardPair.width) :
    armRank T.standardPair.source h j ≤ T.nu.colLen 0 :=
  LRTriple.FitsRectangle.standardArmRank_bound T (T.fitsRectangle_of_pos hT) h j hj

/-- Adding the increasing columns along one standard arm gives all its arrow shapes. -/
@[expose]
def standardArmCertificate (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) (h : Fin 3) :
    ArmShapeCertificate (armRank T.standardPair.source h)
      (armWeight (eulerWeightRight T.standardPair.target) h) T.standardPair.width :=
  LRTriple.FitsRectangle.standardArmCertificate T (T.fitsRectangle_of_pos hT) h

/-- The arrow partitions of the standard pair are obtained by adding its columns.
This construction uses positivity only for the existing LR rectangle bounds. -/
@[expose]
def standardPair_shapeCertificate (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) :
    ThreeArmShapeCertificate T.standardPair.source (eulerWeightRight T.standardPair.target) :=
  LRTriple.FitsRectangle.standardPair_shapeCertificate T (T.fitsRectangle_of_pos hT)

/-- The certificate retains the given initial triple exactly. -/
theorem standardPair_shapeCertificate_toTriple (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) :
    (standardPair_shapeCertificate T hT).toTriple = T :=
  LRTriple.FitsRectangle.standardPair_shapeCertificate_toTriple T (T.fitsRectangle_of_pos hT)

end StretchedLRFiniteness.Skeleton
