/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmLocalCharacters
import Mathlib.Tactic

/-! # Collapse of the finite Cauchy sum to the certified arrow shapes -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open YoungDiagram Quiver.RepSpace TauCeti

/-- Along one arm, nonzero local Hom factors force every partial certified shape. -/
theorem cauchyArmShape_eq_certificate_of_nonzero_armFactors {W : ℕ}
    {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a theta)
    (p : ThreeArmCauchyAssignment a theta) (h : Fin 3)
    (hp : ∀ j : Fin W,
      Module.finrank ℂ (threeArmVertexCharacterSpace a theta p (.inl (h, j))) ≠ 0)
    (n : ℕ) (hn : n ≤ W) : cauchyArmShape p h n = C.shape h n := by
  classical
  induction n with
  | zero => rw [cauchyArmShape_zero, C.initial]
  | succ n ih =>
    have hn' : n < W := by lia
    let j : Fin W := ⟨n, hn'⟩
    have hpj := hp j
    rw [threeArm_armVertex_finrank] at hpj
    split_ifs at hpj with hc
    · apply rowLen_injective
      funext i
      have hb : (C.shape h (n + 1)).colLen 0 ≤ a (.inl (h, j)) := by
        simpa only [armRank, dite_eq_left hn'] using C.source_bound h n hn'
      by_cases hi : i < a (.inl (h, j))
      · have hr := hc.2.2 ⟨i, hi⟩
        rw [ih (by lia)] at hr
        have hi' : i < armRank a h n := by
          simpa only [armRank, dite_eq_left hn'] using hi
        have hr' := C.local_weight h n hn' i hi'
        simp only [armWeight, dite_eq_left hn'] at hr'
        exact_mod_cast (show ((cauchyArmShape p h (n + 1)).rowLen i : ℤ) =
          (C.shape h (n + 1)).rowLen i by lia)
      · rw [rowLen_eq_zero_of_colLen_le (hc.2.1.trans (Nat.le_of_not_gt hi)),
          rowLen_eq_zero_of_colLen_le (hb.trans (Nat.le_of_not_gt hi))]
    · exact (hpj rfl).elim

/-- Every nonzero summand of the complete finite Cauchy sum has the certified tuple. -/
theorem cauchyAssignment_eq_certificate_of_prod_ne_zero {W : ℕ}
    {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a theta)
    (p : ThreeArmCauchyAssignment a theta)
    (hp : (∏ q : ThreeArm W, Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q)) ≠ 0) :
    p = C.toCauchyAssignment := by
  classical
  have hpv (q : ThreeArm W) :
      Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp) q (Finset.mem_univ q)
  funext e
  apply ofPartition_injective
  rw [ThreeArmShapeCertificate.ofPartition_toCauchyAssignment]
  have he := cauchyArmShape_eq_certificate_of_nonzero_armFactors C p (threeArmArrowLabel e).1
    (fun j ↦ hpv (.inl ((threeArmArrowLabel e).1, j)))
    ((threeArmArrowLabel e).2.val + 1) (Nat.succ_le_of_lt (threeArmArrowLabel e).2.isLt)
  rw [cauchyArmShape_succ, ← threeArmArrow_eq_index e] at he
  exact he

/-- The complete finite character calculation for a valid certificate, with no
nonvanishing assumption and no general certificate-existence premise. -/
theorem threeArm_certificate_multiplicity_of_pos_width {W : ℕ} (hW : 0 < W)
    {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a theta) :
    Module.finrank ℂ (semiInvariants ℂ a theta) =
      Nat.card (LRTableau C.toTriple.lam C.toTriple.nu C.toTriple.mu) := by
  classical
  rw [threeArm_finrank_semiInvariants_eq_sum_prod]
  rw [Finset.sum_eq_single C.toCauchyAssignment]
  · rw [Fintype.prod_sum_type]
    have hp : (∏ v : Fin 3 × Fin W,
        Module.finrank ℂ (threeArmVertexCharacterSpace a theta C.toCauchyAssignment (.inl v))) =
        1 := by
      apply Finset.prod_eq_one
      rintro ⟨h, j⟩ _
      exact threeArm_armVertex_finrank_certificate C h j
    rw [hp, one_mul, Fintype.prod_unique]
    exact threeArm_centerVertex_finrank_certificate hW C
  · intro p _ hne
    by_contra hp
    exact hne (cauchyAssignment_eq_certificate_of_prod_ne_zero C p hp)
  · simp

end StretchedLRFiniteness.Skeleton
