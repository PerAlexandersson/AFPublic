/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJets
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Evaluation and first jets on one polynomial principal open -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- Evaluation on the principal open where `s` does not vanish. -/
def principalEval (s : MvPolynomial σ k) (x : σ → k) (hs : eval x s ≠ 0) :
    Localization.Away s →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom s (f := aeval x) hs.isUnit

@[simp]
theorem principalEval_algebraMap (s : MvPolynomial σ k) (x : σ → k)
    (hs : eval x s ≠ 0) (p : MvPolynomial σ k) :
    principalEval s x hs (algebraMap _ (Localization.Away s) p) = eval x p :=
  IsLocalization.Away.lift_eq s hs.isUnit p

/-- First-order evaluation on a principal open, including all inverse entries. -/
def principalJetEval (s : MvPolynomial σ k) (x v : σ → k) (hs : eval x s ≠ 0) :
    Localization.Away s →ₐ[k] DualNumber k :=
  IsLocalization.Away.liftAlgHom s (f := jetEval x v)
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa using hs.isUnit))

@[simp]
theorem principalJetEval_algebraMap (s : MvPolynomial σ k) (x v : σ → k)
    (hs : eval x s ≠ 0) (p : MvPolynomial σ k) :
    principalJetEval s x v hs (algebraMap _ (Localization.Away s) p) = jetEval x v p := by
  exact IsLocalization.Away.lift_eq (g := (jetEval x v).toRingHom) s
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa using hs.isUnit)) p

/-- The value component of a principal-open first jet is ordinary evaluation. -/
theorem fst_principalJetEval (s : MvPolynomial σ k) (x v : σ → k)
    (hs : eval x s ≠ 0) (p : Localization.Away s) :
    (principalJetEval s x v hs p).fst = principalEval s x hs p := by
  have h : (TrivSqZeroExt.fstHom k k k).comp (principalJetEval s x v hs) =
      principalEval s x hs := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    refine RingHom.ext fun q ↦ ?_
    simp
  exact AlgHom.congr_fun h p

/-- A finite family over one principal open has a common positive denominator
exponent. Thus every numerator can be put on the same character ray. -/
theorem exists_common_principal_denominator {J : Type*} [Finite J]
    (s : MvPolynomial σ k) (f : J → Localization.Away s) :
    ∃ (M : ℕ) (p : J → MvPolynomial σ k), 0 < M ∧ ∀ j,
      algebraMap _ (Localization.Away s) (p j) =
        algebraMap _ (Localization.Away s) s ^ M * f j := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have h (j : J) : ∃ (n : ℕ) (p : MvPolynomial σ k),
      f j * algebraMap _ (Localization.Away s) s ^ n =
        algebraMap _ (Localization.Away s) p := IsLocalization.Away.surj s (f j)
  choose n a ha using h
  let M := 1 + Finset.univ.sup n
  have hn (j : J) : n j ≤ M :=
    (Finset.le_sup (Finset.mem_univ j)).trans (by dsimp [M]; lia)
  refine ⟨M, fun j ↦ s ^ (M - n j) * a j, by dsimp [M]; lia, fun j ↦ ?_⟩
  rw [map_mul, map_pow, ← ha j]
  calc
    _ = algebraMap _ (Localization.Away s) s ^ ((M - n j) + n j) * f j := by
      rw [pow_add]
      ring
    _ = _ := by rw [Nat.sub_add_cancel (hn j)]

end MvPolynomial

namespace MvPolynomial

variable {k σ : Type*} [Field k] [Infinite k]

/-- Polynomial identities can be checked on the principal open of a nonzero polynomial. -/
theorem eq_zero_of_eval_eq_zero_on_principal {d p : MvPolynomial σ k} (hd : d ≠ 0)
    (hp : ∀ x : σ → k, eval x d ≠ 0 → eval x p = 0) : p = 0 := by
  have h : p * d = 0 := by
    refine funext fun x ↦ ?_
    rw [map_mul, map_zero]
    by_cases hx : eval x d = 0
    · rw [hx, mul_zero]
    · rw [hp x hx, zero_mul]
  exact (mul_eq_zero.mp h).resolve_right hd

end MvPolynomial
