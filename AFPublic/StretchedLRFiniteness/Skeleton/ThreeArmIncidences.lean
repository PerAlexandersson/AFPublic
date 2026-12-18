/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMonotone
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmTensorCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexCauchyCharacters
import Mathlib.Tactic

/-! # The actual incidence fibres of the inward three-arm quiver -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Spanning

/-- The actual arrow labelled by its arm and its noncentral source. -/
abbrev threeArmArrowIndex {W : ℕ} (h : Fin 3) (j : Fin W) : ArrowIndex (ThreeArm W) :=
  ⟨.inl (h, j), threeArmSuccessor h j, threeArmArrow h j⟩

/-- The explicit arrow has its prescribed label. -/
theorem threeArmArrowLabel_index {W : ℕ} (h : Fin 3) (j : Fin W) :
    threeArmArrowLabel (threeArmArrowIndex h j) = (h, j) := rfl

/-- These labels enumerate every actual arrow, with no choice of parallel-arrow index. -/
theorem threeArmArrow_eq_index {W : ℕ} (e : ArrowIndex (ThreeArm W)) :
    e = threeArmArrowIndex (threeArmArrowLabel e).1 (threeArmArrowLabel e).2 :=
  threeArmArrowLabel_injective rfl

/-- A successor is an arm vertex precisely at its immediately preceding index. -/
theorem threeArmSuccessor_eq_arm_iff {W : ℕ} (h h' : Fin 3) (k j : Fin W) :
    threeArmSuccessor h k = .inl (h', j) ↔ h = h' ∧ k.val + 1 = j.val := by
  unfold threeArmSuccessor
  split_ifs with hk
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
  · simp only [false_iff, not_and]
    intro _ hh
    have := j.isLt
    lia

/-- A successor is central precisely at the final arrow on its arm. -/
theorem threeArmSuccessor_eq_center_iff {W : ℕ} (h : Fin 3) (j : Fin W) :
    threeArmSuccessor h j = .inr () ↔ j.val + 1 = W := by
  unfold threeArmSuccessor
  split_ifs with hj
  · simp only [false_iff]
    lia
  · simp only [true_iff]
    have := j.isLt
    lia

/-- The predecessor index at a non-leaf vertex. -/
@[expose]
def threeArmPredIndex {W : ℕ} (j : Fin W) (hj : 0 < j.val) : Fin W :=
  ⟨j.val - 1, by have := j.isLt; lia⟩

/-- The preceding arrow's head is exactly the given interior vertex. -/
theorem threeArmPredIndex_head {W : ℕ} (h : Fin 3) (j : Fin W) (hj : 0 < j.val) :
    threeArmSuccessor h (threeArmPredIndex j hj) = .inl (h, j) :=
  (threeArmSuccessor_eq_arm_iff _ _ _ _).mpr ⟨rfl, by dsimp [threeArmPredIndex]; lia⟩

/-- Every arrow with an interior vertex as head is its unique preceding arrow. -/
theorem threeArmArrow_eq_pred_of_head {W : ℕ} (e : ArrowIndex (ThreeArm W))
    (h : Fin 3) (j : Fin W) (hj : 0 < j.val) (he : e.2.1 = .inl (h, j)) :
    e = threeArmArrowIndex h (threeArmPredIndex j hj) := by
  apply threeArmArrowLabel_injective
  rw [threeArmArrowLabel_index]
  have ht := threeArmArrowLabel_target e
  rw [he] at ht
  obtain ⟨hh, hk⟩ := (threeArmSuccessor_eq_arm_iff _ _ _ _).mp ht.symm
  apply Prod.ext hh
  apply Fin.ext
  dsimp only [threeArmPredIndex]
  lia

/-- Every arrow with the given tail is its uniquely labelled outgoing arrow. -/
theorem threeArmArrow_eq_of_tail {W : ℕ} (e : ArrowIndex (ThreeArm W))
    (h : Fin 3) (j : Fin W) (he : e.1 = .inl (h, j)) :
    e = threeArmArrowIndex h j := by
  apply threeArmArrowLabel_injective
  exact Sum.inl.inj ((threeArmArrowLabel_source e).symm.trans he)

/-- A leaf has no incoming arrow. -/
theorem threeArmArrow_head_ne_leaf {W : ℕ} (e : ArrowIndex (ThreeArm W))
    (h : Fin 3) (j : Fin W) (hj : j.val = 0) : e.2.1 ≠ .inl (h, j) := by
  intro he
  have ht := threeArmArrowLabel_target e
  rw [he] at ht
  have hh := ((threeArmSuccessor_eq_arm_iff _ _ _ _).mp ht.symm).2
  lia

/-- The central vertex has no outgoing arrow. -/
theorem threeArmArrow_tail_ne_center {W : ℕ} (e : ArrowIndex (ThreeArm W)) :
    e.1 ≠ .inr () := by
  rw [threeArmArrowLabel_source]
  exact Sum.inl_ne_inr

/-- The exact set of head and tail incidences at an actual three-arm vertex. -/
abbrev ThreeArmIncidenceFiber {W : ℕ} (q : ThreeArm W) :=
  {s : ArrowIndex (ThreeArm W) ⊕ ArrowIndex (ThreeArm W) // arrowIncidenceVertex s = q}

/-- An interior vertex has its unique incoming head and outgoing tail, in that order. -/
@[expose]
def threeArmInteriorIncidenceEquiv {W : ℕ} (h : Fin 3) (j : Fin W) (hj : 0 < j.val) :
    ThreeArmIncidenceFiber (.inl (h, j)) ≃ PUnit.{1} ⊕ PUnit.{1} where
  toFun s := match s.val with
    | .inl _ => .inl PUnit.unit
    | .inr _ => .inr PUnit.unit
  invFun s := match s with
    | .inl _ => ⟨.inl (threeArmArrowIndex h (threeArmPredIndex j hj)),
        threeArmPredIndex_head h j hj⟩
    | .inr _ => ⟨.inr (threeArmArrowIndex h j), rfl⟩
  left_inv s := by
    rcases s with ⟨s, hs⟩
    apply Subtype.ext
    cases s with
    | inl e => exact congrArg Sum.inl (threeArmArrow_eq_pred_of_head e h j hj hs).symm
    | inr e => exact congrArg Sum.inr (threeArmArrow_eq_of_tail e h j hs).symm
  right_inv s := by cases s with
    | inl u => cases u; rfl
    | inr u => cases u; rfl

/-- A leaf has exactly its outgoing tail incidence. -/
@[expose]
def threeArmLeafIncidenceEquiv {W : ℕ} (h : Fin 3) (j : Fin W) (hj : j.val = 0) :
    ThreeArmIncidenceFiber (.inl (h, j)) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨.inr (threeArmArrowIndex h j), rfl⟩
  left_inv s := by
    rcases s with ⟨s, hs⟩
    cases s with
    | inl e => exact (threeArmArrow_head_ne_leaf e h j hj hs).elim
    | inr e => exact Subtype.ext (congrArg Sum.inr (threeArmArrow_eq_of_tail e h j hs).symm)
  right_inv u := by cases u; rfl

/-- The final noncentral index, when an arm is nonempty. -/
@[expose]
def threeArmLastIndex {W : ℕ} (hW : 0 < W) : Fin W := ⟨W - 1, by lia⟩

/-- The final arrow on each nonempty arm ends at the centre. -/
theorem threeArmLastIndex_head {W : ℕ} (hW : 0 < W) (h : Fin 3) :
    threeArmSuccessor h (threeArmLastIndex hW) = .inr () :=
  (threeArmSuccessor_eq_center_iff _ _).mpr (by dsimp [threeArmLastIndex]; lia)

/-- At the centre of nonempty arms there is exactly one head incidence for each arm. -/
@[expose]
def threeArmCenterIncidenceEquiv {W : ℕ} (hW : 0 < W) :
    ThreeArmIncidenceFiber (W := W) (.inr ()) ≃ Fin 3 where
  toFun s := by
    rcases s with ⟨s, hs⟩
    cases s with
    | inl e => exact (threeArmArrowLabel e).1
    | inr e => exact (threeArmArrow_tail_ne_center e hs).elim
  invFun h := ⟨.inl (threeArmArrowIndex h (threeArmLastIndex hW)),
    threeArmLastIndex_head hW h⟩
  left_inv s := by
    rcases s with ⟨s, hs⟩
    cases s with
    | inr e => exact (threeArmArrow_tail_ne_center e hs).elim
    | inl e =>
      apply Subtype.ext
      apply congrArg Sum.inl
      apply threeArmArrowLabel_injective
      change ((threeArmArrowLabel e).1, threeArmLastIndex hW) = threeArmArrowLabel e
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change e.2.1 = .inr () at hs
        have ht := threeArmArrowLabel_target e
        rw [hs] at ht
        have hh := (threeArmSuccessor_eq_center_iff _ _).mp ht.symm
        dsimp only [threeArmLastIndex]
        lia
  right_inv _ := rfl

/-- Three arm labels in the order used by the associated binary tensor product. -/
@[expose]
def threeArmTensorTagEquiv : Fin 3 ≃ (PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1} where
  toFun h := if h = 0 then .inl (.inl PUnit.unit)
    else if h = 1 then .inl (.inr PUnit.unit) else .inr PUnit.unit
  invFun s := match s with
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr _ => 2
  left_inv h := by fin_cases h <;> rfl
  right_inv s := by
    rcases s with (u | u) | u <;> cases u <;> rfl

end StretchedLRFiniteness.Skeleton
