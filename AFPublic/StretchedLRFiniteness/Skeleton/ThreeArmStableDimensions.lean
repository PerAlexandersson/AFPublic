/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMonotone
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import Mathlib.Tactic

/-! # Stable-negative three-arm pairs have monotone dimensions -/

public section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- The left Euler character is the rank minus the unique preceding rank, or the
rank itself at a leaf. -/
theorem threeArm_eulerWeightLeft_arm {W : ℕ} (a : ThreeArm W → ℕ) (h : Fin 3) (j : Fin W) :
    eulerWeightLeft a (.inl (h, j)) = (a (.inl (h, j)) : ℤ) -
      if hj : 0 < j.val then (a (.inl (h, ⟨j.val - 1, by lia⟩)) : ℤ) else 0 := by
  classical
  let : DecidableEq (ThreeArm W) := fun i j ↦ Classical.propDecidable (i = j)
  rw [eulerWeightLeft]
  rw [← Reduction.coordLeftEulerWeight_eq_eulerForm, Reduction.coordLeftEulerWeight]
  by_cases hj : 0 < j.val
  · let prev : Fin W := ⟨j.val - 1, by have := j.isLt; lia⟩
    have hr (u : ThreeArm W) : threeArmRel u (.inl (h, j)) ↔ u = .inl (h, prev) := by
      cases u with
      | inr u => simp only [threeArmRel, Sum.inr_ne_inl]
      | inl u =>
        rcases u with ⟨h', k⟩
        simp only [threeArmRel, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        dsimp only [prev]
        constructor <;> rintro ⟨hh, hk⟩ <;> exact ⟨hh, by lia⟩
    have hcard (u : ThreeArm W) : Fintype.card (u ⟶ Sum.inl (h, j)) =
        if u = .inl (h, prev) then 1 else 0 := by
      change Fintype.card (PLift (threeArmRel u (.inl (h, j)))) = _
      by_cases hu : u = .inl (h, prev) <;> simp only [← hr] at hu ⊢ <;> simp [hu]
    simp only [hcard, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, dite_eq_left hj]
    rfl
  · have hcard (u : ThreeArm W) : Fintype.card (u ⟶ Sum.inl (h, j)) = 0 := by
      have hr : ¬threeArmRel u (.inl (h, j)) := by
        cases u with
        | inr u => exact False.elim
        | inl u =>
          rcases u with ⟨h', k⟩
          rintro ⟨_, hk⟩
          lia
      change Fintype.card (PLift (threeArmRel u (.inl (h, j)))) = 0
      simp [hr]
    simp only [hcard, Nat.cast_zero, zero_mul, Finset.sum_const_zero, dite_eq_right hj]

/-- Successor inequalities give both monotonicity along each arm and its central bound. -/
theorem threeArmArmMonotone_of_steps {W : ℕ} (a : ThreeArm W → ℕ)
    (ha : ∀ h j, a (.inl (h, j)) ≤ a (threeArmSuccessor h j)) : ThreeArmArmMonotone a := by
  intro h
  have hm : Monotone (armRank a h) := monotone_nat_of_le_succ fun n ↦ by
    by_cases hn : n < W
    · have he := ha h ⟨n, hn⟩
      by_cases hs : n + 1 < W
      · simpa only [armRank, threeArmSuccessor, dite_eq_left hn, dite_eq_left hs] using he
      · simpa only [armRank, threeArmSuccessor, dite_eq_left hn, dite_eq_right hs] using he
    · have hn' : ¬n + 1 < W := by lia
      simp only [armRank, dite_eq_right hn, dite_eq_right hn', le_refl]
  constructor
  · intro i j hij
    simpa only [armRank, dite_eq_left i.isLt, dite_eq_left j.isLt] using hm hij
  · intro j
    simpa only [armRank, dite_eq_left j.isLt, dite_eq_right (Nat.lt_irrefl W)] using hm j.isLt.le

theorem threeArmArmMonotone_of_stable_pair {W : ℕ} {a b : ThreeArm W → ℕ}
    (A : CoordRep ℂ (ThreeArm W) a) (B : CoordRep ℂ (ThreeArm W) b)
    (hA : IsStable (eulerWeightRight b) A) (hB : IsStable (eulerWeightLeft a) B)
    (hac : 0 < a (.inr ())) (hbc : 0 < b (.inr ())) :
    ThreeArmArmMonotone a ∧ ThreeArmArmMonotone b := by
  have hb : ∀ n : ℕ, ∀ hn : n < W, ∀ h : Fin 3,
      b (.inl (h, ⟨n, hn⟩)) ≤ b (threeArmSuccessor h ⟨n, hn⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn h
      by_contra hd
      have hw := threeArm_weight_neg_of_dimension_drop B hB hbc h ⟨n, hn⟩
        (Nat.lt_of_not_ge hd)
      rw [threeArm_eulerWeightLeft_arm] at hw
      by_cases hpos : 0 < n
      · rw [dite_eq_left hpos] at hw
        let k : Fin W := ⟨n - 1, by lia⟩
        have hs : threeArmSuccessor h k = .inl (h, ⟨n, hn⟩) :=
          by
            have hk : k.val + 1 < W := by dsimp [k]; lia
            simp only [threeArmSuccessor, dite_eq_left hk, Sum.inl.injEq, Prod.mk.injEq]
            exact ⟨True.intro, Fin.ext (by dsimp [k]; lia)⟩
        have hdrop : a (threeArmSuccessor h k) < a (.inl (h, k)) := by
          rw [hs]
          change a (.inl (h, ⟨n, hn⟩)) < a (.inl (h, ⟨n - 1, _⟩))
          exact_mod_cast (show (a (.inl (h, ⟨n, hn⟩)) : ℤ) <
            a (.inl (h, ⟨n - 1, by lia⟩)) by lia)
        have hw' := threeArm_weight_neg_of_dimension_drop A hA hac h k hdrop
        rw [threeArm_eulerWeightRight_arm] at hw'
        have hp := ih (n - 1) (by lia) (by lia) h
        have hp' : (b (.inl (h, k)) : ℤ) ≤ b (threeArmSuccessor h k) := by
          exact_mod_cast hp
        lia
      · rw [dite_eq_right hpos, sub_zero] at hw
        exact (not_lt_of_ge (Int.natCast_nonneg _)) hw
  have ha : ∀ h j, a (.inl (h, j)) ≤ a (threeArmSuccessor h j) := by
    intro h j
    by_contra hd
    have hw := threeArm_weight_neg_of_dimension_drop A hA hac h j (Nat.lt_of_not_ge hd)
    rw [threeArm_eulerWeightRight_arm] at hw
    have hp : (b (.inl (h, j)) : ℤ) ≤ b (threeArmSuccessor h j) := by
      exact_mod_cast hb j.val j.isLt h
    lia
  exact ⟨threeArmArmMonotone_of_steps a ha,
    threeArmArmMonotone_of_steps b (fun h j ↦ hb j.val j.isLt h)⟩

/-- The actual terminal hypotheses, without sincerity or primitivity, supply both
monotone dimension vectors needed by the finite Cauchy calculation. -/
theorem threeArmArmMonotone_of_isStableNegative (p : ThreeArmPair)
    (hp : p.toPair.IsStableNegative) :
    ThreeArmArmMonotone p.source ∧ ThreeArmArmMonotone p.target := by
  have hsa := hp.2.1
  have hsb := hp.2.2.1
  change GenericallyStable p.source (eulerWeightRight p.target) at hsa
  change GenericallyStable p.target (eulerWeightLeft p.source) at hsb
  obtain ⟨x, hx⟩ := MvPolynomial.Generically.exists_point hsa
  obtain ⟨y, hy⟩ := MvPolynomial.Generically.exists_point hsb
  have hda := hp.2.2.2.1
  have hdb := hp.2.2.2.2
  change 1 < 1 - eulerForm (ThreeArm p.width) (fun v ↦ (p.source v : ℤ))
    (fun v ↦ (p.source v : ℤ)) at hda
  change 1 < 1 - eulerForm (ThreeArm p.width) (fun v ↦ (p.target v : ℤ))
    (fun v ↦ (p.target v : ℤ)) at hdb
  exact threeArmArmMonotone_of_stable_pair _ _ hx hy
    (threeArm_center_pos_of_selfEuler_neg p.source (by lia))
    (threeArm_center_pos_of_selfEuler_neg p.target (by lia))

end StretchedLRFiniteness.Skeleton
