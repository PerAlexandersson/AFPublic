/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmDensity
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmScaling
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmShear
public import AFPublic.StretchedLRFiniteness.Skeleton.LeadingCover
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmFiniteMultiplicity
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import all AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import Mathlib.Tactic

/-! # Leading lifts and uniform product spans on the original three arms -/

public section

namespace StretchedLRFiniteness.Skeleton

open LittlewoodRichardson Quiver.RepSpace MvPolynomial

variable {W : ℕ} {a : ThreeArm W → ℕ} {θ : ThreeArm W → ℤ}

private theorem terminal_bound (C : ThreeArmShapeCertificate a θ) (h : Fin 3) :
    (C.shape h W).colLen 0 ≤ a (.inr ()) := by
  rw [← armRank_center a h]
  exact (C.arm h).incoming_bound le_rfl

theorem ThreeArmShapeCertificate.level_count (C : ThreeArmShapeCertificate a θ)
    (hW : 0 < W) (n : ℕ) (hn : 0 < n) :
    (lrLevel (a (.inr ())) (C.shape 0 W) (C.shape 1 W) C.nu n).ncard =
      Module.finrank ℂ (semiInvariants ℂ a (n • θ)) := by
  refine (ehrhart_lrPolytopeAt (terminal_bound C 0) (terminal_bound C 1)
    C.complement.right_bound hn).trans ?_
  change lrStretch C.toTriple.lam C.toTriple.mu C.toTriple.nu n = _
  rw [← biStretch_one_left, ← C.biStretch_eq (M := 1) (by lia) n,
    ← threeArm_certificate_multiplicity_of_pos_width hW, one_smul]

/-- Every integral LR pattern lifts on the entire original three-arm ray.
This includes signed arm weights, rank drops and zero vertices. -/
theorem ThreeArmShapeCertificate.leadingLifts (C : ThreeArmShapeCertificate a θ)
    (hW : 0 < W) (B : ℕ) :
    Nonempty (LeadingLifts (Q := threeArmQuiver W) a θ (a (.inr ()))
      (C.shape 0 W) (C.shape 1 W) C.nu B) := by
  apply leadingLifts_of_triangular (ArmSlice.restrict a) (fun n hn _ => C.level_count hW n hn)
  intro n _ _ f hf hne
  have H := ArmSlice.restrict_ne_zero hf hne
  exact ⟨H, ArmSlice.triangular hf, ArmSlice.weight C hf
    (mem_support_iff.mp (MonomialOrder.lex.degree_mem_support H))⟩

/-- Uniform generation on three arms, with a fixed factor degree
depending only on the LR coefficient and dimension. -/
theorem exists_uniform_threeArm_product_span {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ e B : ℕ, 0 < e ∧ e ≤ B ∧ ∀ {W : ℕ}, 0 < W →
      ∀ {a : ThreeArm W → ℕ} {θ : ThreeArm W → ℤ} (C : ThreeArmShapeCertificate a θ),
      lrStretch (C.shape 0 W) (C.shape 1 W) C.nu 1 = k →
      lrDim (C.shape 0 W) (C.shape 1 W) C.nu = d →
      ∀ n : ℕ, B < n → semiInvariants ℂ a (n • θ) =
        semiInvariants ℂ a (e • θ) * semiInvariants ℂ a ((n - e) • θ) := by
  obtain ⟨e, B, he, heb, hs⟩ := exists_uniform_lrLevel_subtraction hk d
  refine ⟨e, B, he, heb, ?_⟩
  intro W hW a θ C hk hd n hn
  obtain ⟨D⟩ := C.leadingLifts hW B
  exact D.product_span he heb (hs _ _ _ _ (terminal_bound C 0) (terminal_bound C 1)
    C.complement.right_bound hk hd) (C.level_count hW) n hn

end StretchedLRFiniteness.Skeleton
