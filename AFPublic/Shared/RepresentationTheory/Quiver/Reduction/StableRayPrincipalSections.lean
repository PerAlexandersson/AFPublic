/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPrincipalJets
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-! # Invariant principal-open functions give sections on one character ray -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k : Type*} {Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ} {theta : Q → ℤ}

/-- An invariant function on a semi-invariant principal open yields a polynomial
section of weight `M • theta` after clearing that same denominator to power `M`. -/
theorem semiInvariant_of_principal_invariant
    {s p : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0)
    (hs : s ∈ semiInvariants k b theta) (M : ℕ) (f : Localization.Away s)
    (hnum : algebraMap _ (Localization.Away s) p =
      algebraMap _ (Localization.Away s) s ^ M * f)
    (hInv : ∀ (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
      (x : RepVar b → k) (hx : MvPolynomial.eval x s ≠ 0)
      (hx' : MvPolynomial.eval (inverseGaugeCoords b g x) s ≠ 0),
      MvPolynomial.principalEval s (inverseGaugeCoords b g x) hx' f =
        MvPolynomial.principalEval s x hx f) :
    p ∈ semiInvariants k b (M • theta) := by
  intro g
  apply sub_eq_zero.mp
  refine MvPolynomial.eq_zero_of_eval_eq_zero_on_principal hs0 fun x hx ↦ ?_
  have hsg := congrArg (MvPolynomial.eval x) (hs g)
  rw [eval_polynomialGaugePullback] at hsg
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at hsg
  have hx' : MvPolynomial.eval (inverseGaugeCoords b g x) s ≠ 0 := by
    rw [hsg]
    exact mul_ne_zero (Units.ne_zero _) hx
  have hpval (y : RepVar b → k) (hy : MvPolynomial.eval y s ≠ 0) :
      MvPolynomial.eval y p = MvPolynomial.eval y s ^ M *
        MvPolynomial.principalEval s y hy f := by
    have h := congrArg (MvPolynomial.principalEval s y hy) hnum
    simpa only [map_mul, map_pow, MvPolynomial.principalEval_algebraMap] using h
  have hspow := congrArg (MvPolynomial.eval x) ((pow_mem_semiInvariants hs M) g)
  rw [eval_polynomialGaugePullback] at hspow
  simp only [map_pow, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at hspow
  rw [map_sub, eval_polynomialGaugePullback]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [hpval _ hx', hpval _ hx, hInv g x hx hx', hspow]
  ring

end Quiver.RepSpace
