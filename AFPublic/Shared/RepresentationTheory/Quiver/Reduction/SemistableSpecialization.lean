/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerKing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound

/-! # Semistability from a complex specialization -/

public section

namespace Quiver.RepSpace.Reduction

open MvPolynomial Module

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}

/-- Evaluating the target determinant over an extension field extends the fixed
source by mapping its arrow coordinates. -/
theorem aeval_schofieldPolyRight {F k : Type} [Field F] [Field k] [Algebra F k]
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep F Q a) (B : CoordRep k Q b) :
    aeval (arrowCoords b b k B) (schofieldPolyRight τ A) =
      schofieldDet τ ((arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F A)) B := by
  let U := (arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F A)
  calc
    _ = aeval (coords U B) (schofieldDetPoly a b τ) := by
      rw [schofieldPolyRight, ← AlgHom.coe_toRingHom, map_eval₂Hom, aeval_eq_eval₂Hom]
      apply eval₂Hom_congr
      · ext t
        simp
      · funext i
        cases i <;> simp [U, coords, Function.comp_apply]
      · rfl
    _ = _ := (schofieldDet_eq_aeval τ U B).symm

/-- If a specialization of the target is Euler-semistable, a determinant
nonzero there also proves semistability of the original target. -/
theorem isSemistable_of_specialization {k : Type} [Field k] [Algebra ℂ k]
    (τ : AIdx a b ≃ VIdx a b) {B : CoordRep k Q b} {W : CoordRep ℂ Q b}
    (hw : IsSemistable (leftEulerWeight a) W)
    (hs : RingHom.ker (aeval (R := ℂ) (arrowCoords b b k B)).toRingHom ≤
      RingHom.ker (eval (arrowCoords b b ℂ W))) :
    IsSemistable (leftEulerWeight a) B := by
  have he := eulerForm_eq_zero_of_schofieldIndex τ
  have hw0 : weight (leftEulerWeight a) b = 0 := (weight_leftEulerWeight a b).trans he
  let m := (∑ i, b i ^ 2 / 4) + 1
  obtain ⟨U, hU⟩ :=
    exists_homSpace_bot_of_semistable_euler a W hw hw0 m (Nat.lt_succ_self _)
  obtain ⟨σ⟩ := exists_schofieldIndex_nsmul he m
  have hn : eval (arrowCoords b b ℂ W) (schofieldPolyRight σ U) ≠ 0 := by
    rw [eval_schofieldPolyRight]
    exact (schofieldDet_ne_zero_iff σ U W).mpr hU
  have hB : aeval (arrowCoords b b k B) (schofieldPolyRight σ U) ≠ 0 := by
    intro hz
    exact hn (hs hz)
  rw [aeval_schofieldPolyRight] at hB
  let U' : CoordRep k Q (m • a) :=
    (arrowCoords _ _ k).symm (algebraMap ℂ k ∘ arrowCoords _ _ ℂ U)
  change schofieldDet σ U' B ≠ 0 at hB
  have hhom := (schofieldDet_ne_zero_iff σ U' B).mp hB
  have hext : Subsingleton (extSpace U' B) := by
    apply (Module.finrank_zero_iff (R := k)).mp
    have hdim := finrank_homSpace_sub_finrank_extSpace U' B
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    rw [hhom, finrank_bot, eulerForm_eq_zero_of_schofieldIndex σ] at hdim
    simpa using hdim
  have hperp := isSemistable_left_of_perp U' B hhom hext
  intro S
  have hS := hperp S
  rw [weight_leftEulerWeight] at hS ⊢
  have hcast (i : Q) : ((m • a) i : ℤ) = (m : ℤ) * (a i : ℤ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  simp only [hcast, eulerForm_mul_left] at hS
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.succ_pos (∑ i, b i ^ 2 / 4)
  exact nonpos_of_mul_nonpos_right hS hm

end Quiver.RepSpace.Reduction
