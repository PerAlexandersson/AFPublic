/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPrincipalJets
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayRationalJacobian

/-! # Kernels of homogenized same-ray trace coordinates -/

public section

noncomputable section

open Matrix

namespace MvPolynomial

variable {k σ J : Type*} [Field k] [Fintype σ]

/-- A Jacobian-kernel vector gives zero first derivatives for all normalized
principal-open functions after one common denominator has been cleared. -/
theorem principalJet_snd_eq_zero_of_auxiliary_kernel
    (s : MvPolynomial σ k) (x : σ → k) (hs : eval x s ≠ 0)
    (M : ℕ) (p : Option J → MvPolynomial σ k) (hp0 : p none = s ^ M)
    (f : J → Localization.Away s)
    (hnum : ∀ j, algebraMap _ (Localization.Away s) (p (some j)) =
      algebraMap _ (Localization.Away s) s ^ M * f j)
    (v : Option σ → k)
    (hv : TauCeti.jacobiMatrixAt (fun j ↦ X none * rename some (p j))
      (Option.elim' 1 x) *ᵥ v = 0) :
    ∀ j, (principalJetEval s x (fun i ↦ v (some i)) hs (f j)).snd = 0 := by
  let w : σ → k := fun i ↦ v (some i)
  let c : DualNumber k := DualNumber.firstOrder 1 (v none)
  let u := jetEval x w s
  let C := c * u ^ M
  have hQ (j : Option J) : (c * jetEval x w (p j)).snd = 0 := by
    rw [jacobiMatrixAt_mulVec_eq_jet] at hv
    have h := congrFun hv j
    simpa only [map_mul, jetEval_X, jetEval_rename, Function.comp_def,
      Option.elim'_some, Option.elim'_none, Pi.zero_apply, w, c] using h
  have hC : C.snd = 0 := by
    simpa only [hp0, map_pow, C, u] using hQ none
  have hC0 : C.fst ≠ 0 := by
    change (c * u ^ M).fst ≠ 0
    simpa only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
      DualNumber.fst_firstOrder, c, u, fst_jetEval, one_mul] using pow_ne_zero M hs
  intro j
  have he : jetEval x w (p (some j)) = u ^ M * principalJetEval s x w hs (f j) := by
    have h := congrArg (principalJetEval s x w hs) (hnum j)
    simpa only [map_mul, map_pow, principalJetEval_algebraMap, u] using h
  have h := hQ (some j)
  rw [he, ← mul_assoc] at h
  change (C * principalJetEval s x w hs (f j)).snd = 0 at h
  simp only [DualNumber.snd_mul, hC, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hC0

/-- The extra homogeneous coordinate is determined by the original tangent
coordinates in the Jacobian kernel, whenever one section is nonzero at the point. -/
theorem auxiliary_kernel_projection_injective {I : Type*}
    (p : I → MvPolynomial σ k) (x : σ → k) (o : I) (ho : eval x (p o) ≠ 0) :
    Function.Injective (fun v : (Matrix.mulVecLin (TauCeti.jacobiMatrixAt
      (fun j ↦ X none * rename some (p j)) (Option.elim' 1 x))).ker ↦
        fun i ↦ v.val (some i)) := by
  intro u v huv
  have hJ : TauCeti.jacobiMatrixAt (fun j ↦ X none * rename some (p j))
      (Option.elim' 1 x) *ᵥ (u.val - v.val) = 0 := by
    change Matrix.mulVecLin (TauCeti.jacobiMatrixAt _ _) (u.val - v.val) = 0
    rw [map_sub, u.property, v.property, sub_self]
  have hs : (fun i ↦ (u.val - v.val) (some i)) = 0 := by
    funext i
    exact sub_eq_zero.mpr (congrFun huv i)
  have hq : (jetEval (Option.elim' 1 x) (u.val - v.val)
      (X none * rename some (p o))).snd = 0 := by
    rw [jacobiMatrixAt_mulVec_eq_jet] at hJ
    exact congrFun hJ o
  have he : jetEval (Option.elim' 1 x) (u.val - v.val) (rename some (p o)) =
      jetEval x 0 (p o) := by
    rw [jetEval_rename]
    change jetEval x (fun i ↦ (u.val - v.val) (some i)) (p o) = _
    rw [hs]
  rw [map_mul, he, jetEval_zero] at hq
  rw [jetEval_X] at hq
  change (DualNumber.firstOrder 1 ((u.val - v.val) none) *
    DualNumber.firstOrder (eval x (p o)) 0).snd = 0 at hq
  simp only [DualNumber.snd_mul, DualNumber.fst_firstOrder, DualNumber.snd_firstOrder,
    mul_zero, zero_add] at hq
  have hn : (u.val - v.val) none = 0 := (mul_eq_zero.mp hq).resolve_right ho
  apply Subtype.ext
  funext i
  cases i with
  | none => exact sub_eq_zero.mp hn
  | some i => exact congrFun huv i

end MvPolynomial
