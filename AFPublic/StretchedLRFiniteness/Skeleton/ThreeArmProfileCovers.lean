/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerProfileCovers
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ConeRemainder
import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.RayOpen
import all AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Finiteness
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmEffectiveCertificate
import all AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmLifts

/-!
# Uniform covers for fixed LR profiles on three-arm quivers

The three-arm calculation in `prelim-the-three-arm-calculation` provides
a shape certificate for each effective character. Its leading lifts
give the starting covers for the reductions in `models-proposition-1`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open LittlewoodRichardson Quiver.RepSpace Quiver.RepSpace.Reduction

/-- The positive-degree Hilbert function of an LR triple of coefficient `k` and dimension `d`. -/
@[expose] def LRProfile (k d : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ lam μ ν : YoungDiagram, lrStretch lam μ ν 1 = k ∧ lrDim lam μ ν = d ∧
    ∀ n : ℕ, 0 < n → lrStretch lam μ ν n = F n

/-- The same level covers both Euler orientations for every positive coefficient
and every dimension up to the specified bound. See `lem:cover`. -/
theorem threeArm_profileCovers_of_dim_le {k d D : ℕ} (hk : 1 ≤ k) (hd : d ≤ D)
    (W : ℕ) (hW : 0 < W) :
    EulerProfileCovers ℂ (ThreeArm W) (LRProfile k d) (lrSubtractionLevel D) := by
  let e := lrSubtractionLevel D
  have he : 0 < e := lrSubtractionLevel_pos D
  have heB : e ≤ 2 * e := by lia
  have hcover (a : ThreeArm W → ℕ) (θ : ThreeArm W → ℤ) :
      ProfileCover ℂ (LRProfile k d) e a θ := by
    rintro F ⟨lam, μ, ν, hkF, hdF, hF⟩ hdim I hI n hn f hf hne
    have heff : semiInvariants ℂ a θ ≠ ⊥ := by
      intro hbot
      have h := (hdim 1 Nat.one_pos).trans (hF 1 Nat.one_pos).symm
      rw [one_smul, hbot, finrank_bot, hkF] at h
      exact (Nat.ne_of_gt hk) h.symm
    obtain ⟨C⟩ := threeArm_exists_shapeCertificate_of_pos_width hW a θ heff
    have hprofile (i : ℕ) (hi : 0 < i) :
        lrStretch (C.shape 0 W) (C.shape 1 W) C.nu i = F i :=
      (ehrhart_lrPolytopeAt (terminal_bound C 0) (terminal_bound C 1)
        C.complement.right_bound hi).symm.trans ((C.level_count hW i hi).trans (hdim i hi))
    have hval : lrStretch (C.shape 0 W) (C.shape 1 W) C.nu 1 = k :=
      (hprofile 1 Nat.one_pos).trans ((hF 1 Nat.one_pos).symm.trans hkF)
    have hdeg : lrDim (C.shape 0 W) (C.shape 1 W) C.nu = d :=
      (lrDim_eq_of_lrStretch_eq (hk.trans_eq hval.symm) (hk.trans_eq hkF.symm)
        (fun i hi => (hprofile i hi).trans (hF i hi).symm)).trans hdF
    obtain ⟨lifts⟩ := C.leadingLifts hW (2 * e)
    let p : PrimeSpectrum (MvPolynomial (RepVar a) ℂ) := ⟨I, hI⟩
    have hp : p ∈ Moduli.rayOpen (k := ℂ) a θ :=
      (Moduli.mem_rayOpen_iff a θ p).mpr ⟨n, hn, f, hf, hne⟩
    exact (lifts.rayOpen_iff he heB (fun i hi ↦
      lrLevel_subtraction_of_dim_le D (terminal_bound C 0) (terminal_bound C 1)
        C.complement.right_bound (hk.trans_eq hval.symm) (hdeg.le.trans hd) i hi.le)
      (C.level_count hW) p).mp hp
  exact fun a b _ => ⟨hcover a (eulerWeightRight b), hcover b (coordLeftEulerWeight a)⟩

/-- One positive level covers both Euler orientations on all three-arm quivers
of positive width for a fixed LR coefficient and dimension. -/
theorem exists_threeArm_profileCovers {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ W : ℕ, 0 < W → EulerProfileCovers ℂ (ThreeArm W) (LRProfile k d) m := by
  exact ⟨_, lrSubtractionLevel_pos d, threeArm_profileCovers_of_dim_le hk le_rfl⟩

end StretchedLRFiniteness.Skeleton
