/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmFiniteMultiplicity
import AFPublic.Shared.RepresentationTheory.GL.CentralCharacterBounds
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmLocalCharacters
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmVertexContractions

/-! # Effectivity supplies the general signed three-arm certificate -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open YoungDiagram Quiver.RepSpace TauCeti

/-- Nonzero local arm multiplicities retain both rank bounds and the signed shift. -/
theorem threeArm_arm_conditions_of_pos {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) (p : ThreeArmCauchyAssignment a theta)
    (hp : ∀ q : ThreeArm W, 0 < Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q))
    (h : Fin 3) (j : Fin W) :
    (cauchyArmShape p h j.val).colLen 0 ≤ a (.inl (h, j)) ∧
      (cauchyArmShape p h (j.val + 1)).colLen 0 ≤ a (.inl (h, j)) ∧
      ∀ i : Fin (a (.inl (h, j))),
        ((cauchyArmShape p h j.val).rowLen i.val : ℤ) + theta (.inl (h, j)) =
          (cauchyArmShape p h (j.val + 1)).rowLen i.val := by
  classical
  have hv := hp (.inl (h, j))
  rw [threeArm_armVertex_finrank] at hv
  split_ifs at hv with hc
  · exact hc
  · exact (Nat.lt_irrefl 0 hv).elim

/-- Positive width and arbitrary effectivity supply the complete signed certificate.
The next vertex bounds the outgoing shape, including at a rank decrease. -/
theorem threeArm_exists_shapeCertificate_of_pos_width {W : ℕ} (hW : 0 < W)
    (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (heff : semiInvariants ℂ a theta ≠ ⊥) : Nonempty (ThreeArmShapeCertificate a theta) := by
  classical
  obtain ⟨p, hp⟩ := threeArm_exists_assignment_pos_vertexCharacter a theta heff
  have hc := hp (.inr ())
  obtain ⟨E⟩ := threeArm_centerVertexEquiv hW a theta p
  rw [(E.linearCharacterSpaceEquiv _).finrank_eq] at hc
  have hshape (h : Fin 3) : ofPartition (p (threeArmArrowIndex h (threeArmLastIndex hW))) =
      cauchyArmShape p h W := (cauchyArmShape_terminal p h hW).symm
  rw [hshape 0, hshape 1, hshape 2] at hc
  have hbounds := centralCharacterSpace_row_bounds _ _ _ _ _ hc
  have hcenter (h : Fin 3) : (cauchyArmShape p h W).colLen 0 ≤ a (.inr ()) := by
    fin_cases h
    · exact hbounds.1
    · exact hbounds.2.1
    · exact hbounds.2.2
  obtain ⟨nu, hnu, _⟩ := exists_complement_of_pos_centralCharacterSpace_unrestricted _ _ _ _ _ hc
  refine ⟨{
    shape := cauchyArmShape p
    initial := cauchyArmShape_zero p
    source_bound := ?_
    target_bound := ?_
    local_weight := ?_
    nu := nu
    complement := hnu }⟩
  · intro h j hj
    have hb := (threeArm_arm_conditions_of_pos a theta p hp h ⟨j, hj⟩).2.1
    simpa only [armRank, dite_eq_left hj] using hb
  · intro h j hj
    by_cases hn : j + 1 < W
    · have hb := (threeArm_arm_conditions_of_pos a theta p hp h ⟨j + 1, hn⟩).1
      simpa only [armRank, dite_eq_left hn] using hb
    · have heq : j + 1 = W := by lia
      rw [heq, armRank_center]
      exact hcenter h
  · intro h j hj i hi
    have hi' : i < a (.inl (h, ⟨j, hj⟩)) := by
      simpa only [armRank, dite_eq_left hj] using hi
    have hw := (threeArm_arm_conditions_of_pos a theta p hp h ⟨j, hj⟩).2.2 ⟨i, hi'⟩
    simpa only [armWeight, dite_eq_left hj] using hw.symm

end StretchedLRFiniteness.Skeleton
