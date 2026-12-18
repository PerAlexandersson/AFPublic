/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmVertexContractions
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmCertificateDegrees
import AFPublic.Shared.RepresentationTheory.GL.EmptyWeylTensor
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmIncidences
import AFPublic.Shared.RepresentationTheory.GL.CentralCharacterHom

/-! # Schur--Hom dimensions on every actual three-arm vertex -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Spanning TauCeti YoungDiagram

/-- The arrow shape after `n` arrows, with an empty incoming shape at the leaf. -/
@[expose]
def cauchyArmShape {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (n : ℕ) : YoungDiagram :=
  if hn : 0 < n ∧ n ≤ W then
    ofPartition (p (threeArmArrowIndex h ⟨n - 1, by lia⟩)) else ⊥

/-- The incoming shape at a leaf is empty. -/
theorem cauchyArmShape_zero {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) : cauchyArmShape p h 0 = ⊥ := by
  simp only [cauchyArmShape, Nat.lt_irrefl, false_and, dite_false]

/-- After an actual arrow, this is precisely that arrow's partition. -/
theorem cauchyArmShape_succ {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) :
    cauchyArmShape p h (j.val + 1) = ofPartition (p (threeArmArrowIndex h j)) := by
  have hn : 0 < j.val + 1 ∧ j.val + 1 ≤ W := by have := j.isLt; lia
  rw [cauchyArmShape, dite_eq_left hn]
  have he : (⟨j.val + 1 - 1, by lia⟩ : Fin W) = j := Fin.ext (by lia)
  rw [he]

/-- The incoming shape at an interior vertex is that of its preceding arrow. -/
theorem cauchyArmShape_pos {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) (hj : 0 < j.val) :
    cauchyArmShape p h j.val =
      ofPartition (p (threeArmArrowIndex h (threeArmPredIndex j hj))) := by
  simp only [cauchyArmShape, dite_eq_left (And.intro hj j.isLt.le), threeArmPredIndex]

/-- The central incoming shape is the final arrow's partition. -/
theorem cauchyArmShape_terminal {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (hW : 0 < W) :
    cauchyArmShape p h W = ofPartition (p (threeArmArrowIndex h (threeArmLastIndex hW))) := by
  simp only [cauchyArmShape, dite_eq_left (And.intro hW (le_refl W)), threeArmLastIndex]

/-- The actual local representation at any arm vertex, including its leaf, is the
incoming dual tensored with the outgoing Weyl module. -/
theorem threeArm_armVertexEquiv {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) :
    Nonempty ((cauchyVertexRep a (threeArmArrowDegree a theta) p (.inl (h, j))).Equiv
      ((weylRepOfShape ℂ (a (.inl (h, j))) (cauchyArmShape p h j.val)).dual.tprod
        (weylRepOfShape ℂ (a (.inl (h, j))) (cauchyArmShape p h (j.val + 1))))) := by
  rw [cauchyArmShape_succ]
  by_cases hj : 0 < j.val
  · rw [cauchyArmShape_pos p h j hj]
    exact threeArm_interiorVertexEquiv a theta p h j hj
  · have hj0 : j.val = 0 := by lia
    rw [hj0, cauchyArmShape_zero]
    obtain ⟨E⟩ := threeArm_leafVertexEquiv a theta p h j hj0
    obtain ⟨F⟩ := nonempty_equiv_weylBotDualTensor (a (.inl (h, j)))
      (ofPartition (p (threeArmArrowIndex h j)))
    exact ⟨E.trans F.symm⟩

open Classical in
/-- The complete local arm multiplicity, including all endpoint-rank vanishings. -/
theorem threeArm_armVertex_finrank {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3) (j : Fin W) :
    Module.finrank ℂ (threeArmVertexCharacterSpace a theta p (.inl (h, j))) =
      if (cauchyArmShape p h j.val).colLen 0 ≤ a (.inl (h, j)) ∧
        (cauchyArmShape p h (j.val + 1)).colLen 0 ≤ a (.inl (h, j)) ∧
        ∀ i : Fin (a (.inl (h, j))),
          ((cauchyArmShape p h j.val).rowLen i.val : ℤ) + theta (.inl (h, j)) =
            (cauchyArmShape p h (j.val + 1)).rowLen i.val then 1 else 0 := by
  obtain ⟨E⟩ := threeArm_armVertexEquiv a theta p h j
  rw [(E.linearCharacterSpaceEquiv _).finrank_eq]
  exact finrank_armCharacterSpace_unrestricted _ _ _ _

/-- A certificate's partition tuple retains every partial certified arm shape. -/
theorem cauchyArmShape_certificate {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}
    (C : ThreeArmShapeCertificate a theta) (h : Fin 3) (n : ℕ) (hn : n ≤ W) :
    cauchyArmShape C.toCauchyAssignment h n = C.shape h n := by
  by_cases hz : n = 0
  · subst n
    rw [cauchyArmShape_zero, C.initial]
  · have hp : 0 < n := Nat.pos_of_ne_zero hz
    rw [cauchyArmShape, dite_eq_left (And.intro hp hn),
      ThreeArmShapeCertificate.ofPartition_toCauchyAssignment, threeArmArrowLabel_index]
    have he : n - 1 + 1 = n := by lia
    simp only [he]

/-- On the certified tuple every arm vertex contributes exactly one. -/
theorem threeArm_armVertex_finrank_certificate {W : ℕ} {a : ThreeArm W → ℕ}
    {theta : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a theta) (h : Fin 3) (j : Fin W) :
    Module.finrank ℂ (threeArmVertexCharacterSpace a theta C.toCauchyAssignment (.inl (h, j))) =
      1 := by
  classical
  rw [threeArm_armVertex_finrank, cauchyArmShape_certificate C h j.val j.isLt.le,
    cauchyArmShape_certificate C h (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
  apply ite_eq_left
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [ThreeArmShapeCertificate.arm, armRank, dite_eq_left j.isLt] using
      (C.arm h).incoming_bound j.isLt.le
  · simpa only [armRank, dite_eq_left j.isLt] using C.source_bound h j.val j.isLt
  · have hi : i.val < armRank a h j.val := by simpa only [armRank, dite_eq_left j.isLt]
      using i.isLt
    simpa only [armWeight, dite_eq_left j.isLt] using
      (C.local_weight h j.val j.isLt i.val hi).symm

/-- On the certified tuple the actual central character multiplicity is the LR count. -/
theorem threeArm_centerVertex_finrank_certificate {W : ℕ} (hW : 0 < W)
    {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a theta) :
    Module.finrank ℂ (threeArmVertexCharacterSpace a theta C.toCauchyAssignment (.inr ())) =
      Nat.card (LRTableau C.toTriple.lam C.toTriple.nu C.toTriple.mu) := by
  obtain ⟨E⟩ := threeArm_centerVertexEquiv hW a theta C.toCauchyAssignment
  rw [(E.linearCharacterSpaceEquiv _).finrank_eq]
  have he (h : Fin 3) : ofPartition (C.toCauchyAssignment
      (threeArmArrowIndex h (threeArmLastIndex hW))) = C.shape h W := by
    rw [← cauchyArmShape_terminal _ h hW, cauchyArmShape_certificate C h W (le_refl W)]
  rw [he 0, he 1, he 2]
  exact finrank_centralCharacterSpace C.complement (C.shape 0 W) (C.shape 1 W)

end StretchedLRFiniteness.Skeleton
