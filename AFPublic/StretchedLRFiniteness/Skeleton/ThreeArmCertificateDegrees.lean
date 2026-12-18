/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmTensorCharacters
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ArmCertificateDegree
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns

/-! # Certificates have exactly the forced finite Cauchy degrees -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ThreeArmShapeCertificate

open YoungDiagram Quiver.RepSpace Quiver.RepSpace.Spanning

variable {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}

/-- The arrow cut degree equals the actual cardinality of the certified shape. -/
theorem shape_card_eq_edgeDegree (C : ThreeArmShapeCertificate a theta) (h : Fin 3)
    (j : Fin W) : ((C.shape h (j.val + 1)).card : ℤ) = threeArmEdgeDegree a theta h j := by
  classical
  have hc := (C.arm h).card_eq (Nat.succ_le_of_lt j.isLt)
  change ((C.shape h (j.val + 1)).card : ℤ) = _ at hc
  rw [hc, threeArmEdgeDegree_eq_sum]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ ↦ k.val)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr (by lia)
  · intro k _ l _ hkl
    exact Fin.ext hkl
  · intro k hk
    have hk' : k < W := by have := j.isLt; have := Finset.mem_range.mp hk; lia
    exact ⟨⟨k, hk'⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (show k ≤ j.val by have := Finset.mem_range.mp hk; lia), rfl⟩
  · intro k _
    simp only [armRank, armWeight, dite_eq_left k.isLt]
    ring

/-- A certificate's shape sizes give the exact natural degrees of the actual arrows. -/
theorem shape_card_eq_arrowDegree (C : ThreeArmShapeCertificate a theta)
    (e : ArrowIndex (ThreeArm W)) :
    (C.shape (threeArmArrowLabel e).1 ((threeArmArrowLabel e).2.val + 1)).card =
      threeArmArrowDegree a theta e := by
  rw [threeArmArrowDegree, ← C.shape_card_eq_edgeDegree, Int.toNat_natCast]

/-- The certified shapes are a genuine tuple of partitions of all forced Cauchy degrees. -/
@[expose]
def toCauchyAssignment (C : ThreeArmShapeCertificate a theta) :
    ThreeArmCauchyAssignment a theta := fun e ↦
  (C.shape (threeArmArrowLabel e).1 ((threeArmArrowLabel e).2.val + 1)).toPartition
    (C.shape_card_eq_arrowDegree e)

/-- The partition tuple retains the certified Young diagrams exactly. -/
theorem ofPartition_toCauchyAssignment (C : ThreeArmShapeCertificate a theta)
    (e : ArrowIndex (ThreeArm W)) :
    ofPartition (C.toCauchyAssignment e) =
      C.shape (threeArmArrowLabel e).1 ((threeArmArrowLabel e).2.val + 1) :=
  ofPartition_toPartition _

end StretchedLRFiniteness.Skeleton.ThreeArmShapeCertificate
