/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.DerivativeSpan
public import Mathlib.Algebra.MvPolynomial.PDeriv
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Partial derivatives along coordinate lines

The linear coefficient along a left coordinate line is the corresponding partial
derivative evaluated at the base point. Proportionality of two right specializations
over an infinite field therefore persists for every left partial derivative.
-/

public section

namespace MvPolynomial

variable {k F σ τ ρ : Type*} [Field k] [Field F] [Algebra k F]

/-- Restriction to one varying left coordinate recovers the corresponding partial derivative. -/
theorem coeff_one_evalLeftLine_single [DecidableEq σ]
    (v : σ → F) (ψ : MvPolynomial τ k →+* MvPolynomial ρ F)
    (p : MvPolynomial (σ ⊕ τ) k) (s : σ) :
    (evalLeftLine v (Pi.single s 1) ψ p).coeff 1 =
      eval₂Hom (C.comp (algebraMap k F)) (Sum.elim (fun i => C (v i)) (fun j => ψ (X j)))
        (pderiv (Sum.inl s) p) := by
  let L := evalLeftLine v (Pi.single s 1) ψ
  let E := eval₂Hom (C.comp (algebraMap k F)) (Sum.elim (fun i => C (v i)) (fun j => ψ (X j)))
  change (L p).coeff 1 = E (pderiv (Sum.inl s) p)
  have he : Polynomial.constantCoeff.comp L = E := by
    apply ringHom_ext
    · intro a
      simp [L, E, evalLeftLine]
    · rintro (i | j) <;> simp [L, E, evalLeftLine]
  have h0 (q : MvPolynomial (σ ⊕ τ) k) : (L q).coeff 0 = E q := DFunLike.congr_fun he q
  have hX (i : σ ⊕ τ) : (L (X i)).coeff 1 = E (pderiv (Sum.inl s) (X i)) := by
    rcases i with i | j
    · simp only [L, evalLeftLine, eval₂Hom_X', Sum.elim_inl, Polynomial.coeff_add,
        Polynomial.coeff_C_succ (n := 0), Polynomial.coeff_X_mul (n := 0),
        Polynomial.coeff_C_zero, zero_add]
      by_cases hi : i = s
      · subst i
        simp only [Pi.single_eq_same, map_one, pderiv_X_self]
      · have hne : Sum.inl i ≠ (Sum.inl s : σ ⊕ τ) := fun e => hi (Sum.inl.inj e)
        rw [pderiv_X_of_ne hne]
        simp only [Pi.single_eq_of_ne hi, map_zero]
    · rw [pderiv_X_of_ne Sum.inr_ne_inl]
      simp [L, evalLeftLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp [L, evalLeftLine]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.mul_coeff_one, h0, hX, hp, pderiv_mul, map_add]
    exact add_comm _ _

/-- Proportional right specializations have proportional left partial derivatives. -/
theorem eval_pderiv_inl_of_eval_mul [Infinite k] (p : MvPolynomial (σ ⊕ τ) k)
    (y z : τ → k) (r : k)
    (h : ∀ x : σ → k, eval (Sum.elim x y) p = r * eval (Sum.elim x z) p)
    (x : σ → k) (s : σ) :
    eval (Sum.elim x y) (pderiv (Sum.inl s) p) =
      r * eval (Sum.elim x z) (pderiv (Sum.inl s) p) := by
  have he : specializeRight y p = C r * specializeRight z p := by
    refine MvPolynomial.funext fun w ↦ ?_
    simpa only [map_mul, eval_C, eval_specializeRight] using h w
  have hd (w : τ → k) :
      specializeRight w (pderiv (Sum.inl s) p) = pderiv s (specializeRight w p) :=
    aeval_sumElim_pderiv_inl p w s
  rw [← eval_specializeRight _ x y, ← eval_specializeRight _ x z, hd, hd, he,
    pderiv_C_mul, map_mul, eval_C]

end MvPolynomial
