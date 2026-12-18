/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SplittingCover
public import AFPublic.Shared.RingTheory.MvPolynomial.PolynomialDepth
import AFPublic.Shared.LinearAlgebra.Matrix.SingleAdjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Testing a rational splitting in codimension one on the determinant

For `local-theorem-1` the lack of regularity of a cokernel map is
detected by an adjugate entry modulo the determinant and denominator.
The minimal support primes of that residue have ambient height at most two.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
/-- Each prime to be tested contains both equations and has a semistable
point in its vanishing set. -/
@[expose] def DivisorialSplitting (a : Q → ℕ) {b : Q → ℕ}
    (A J : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop :=
  ∃ (s : MvPolynomial (RepVar b) ℂ) (V W : Matrix (AIdx a b) (AIdx a b)
      (MvPolynomial (RepVar b) ℂ)),
    IsRelPrime A.det s ∧ s • J + V * A = A * W ∧
    ∀ P : Ideal (MvPolynomial (RepVar b) ℂ), P.IsPrime → P.height ≤ 2 →
      A.det ∈ P → s ∈ P →
      (∃ B : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) B ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ B))) →
      ∃ u ∈ liftDenominators A V s, u ∉ P

open Classical in
/-- A class regular in codimension one on the semistable divisor extends
over the entire semistable divisor. -/
theorem DivisorialSplitting.regular {A J : PMat}
    (h : DivisorialSplitting a A J) (hf : A.det ≠ 0) : RegularSplitting a A J := by
  obtain ⟨s, V, W, hs, he, hreg⟩ := h
  refine ⟨s, V, W, hs, he, fun B hB _ ↦ ?_⟩
  let I : Ideal Poly := Ideal.span {A.det, s}
  let x := arrowCoords b b ℂ B
  let H := A.adjugate * V
  have hh (i : AIdx a b × AIdx a b) :
      ∃ u, u * H i.1 i.2 ∈ I ∧ eval x u ≠ 0 := by
    by_contra! hn
    have hc : I.colon {H i.1 i.2} ≤ RingHom.ker (eval x) :=
      fun u hu ↦ hn u (Submodule.mem_colon_singleton.mp hu)
    have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hp, hP⟩ := Ideal.exists_minimalPrimes_le hc
    have hp' : P.IsPrime := hp.1.1
    have hl : I ≤ P := Ideal.le_colon.trans hp.1.2
    have ht := height_le_two_of_pair_colon hp hf hs
    obtain ⟨u, ⟨S, T, hu⟩, hnu⟩ := hreg P hp' ht
      (hl (Ideal.subset_span (by simp))) (hl (Ideal.subset_span (by simp))) ⟨B, hB, hP⟩
    exact hnu (hp.1.2 (Submodule.mem_colon_singleton.mpr
      (Matrix.single_adjugate_mem_pair_of_smul_eq A s u hu i.1 i.2)))
  choose v hv hv' using hh
  let u := ∏ i, v i
  have hu : ∀ i j, (A.adjugate * (u • V)) i j ∈ I := by
    intro i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mem_of_dvd _ (mul_dvd_mul_right
      (Finset.dvd_prod_of_mem v (Finset.mem_univ (i, j))) _) (hv (i, j))
  refine ⟨u, (Matrix.single_adjugate_mem_pair_iff A s hf hs (u • V)).mp hu, ?_⟩
  rw [show u = ∏ i, v i from rfl, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv' i

end Quiver.RepSpace
