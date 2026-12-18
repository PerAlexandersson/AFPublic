/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySpanningAssembly
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedAssembly
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# Primitive stopping from smaller coefficients and stable-ray degree

## Main declarations

* `degree_le_of_nontrivial_dimension_divisor`: a nonprimitive stable negative target has
  degree bounded explicitly by the smaller-coefficient LR degree bound.
* `primitiveDimension_of_large_degree`: the large-degree branch is primitive.

Source: companion revision 6b849680, `moduli-theorem-4`, primitive-target paragraph,
and `reduction-the-reduced-pair-used-in-the-final-argument`. This is algebraic;
no fine quotient or line-bundle construction occurs.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- A nontrivial dimension divisor has a strictly smaller positive coefficient, so its
ordinary LR degree is covered by the induction hypothesis. -/
theorem degree_le_of_nontrivial_dimension_divisor {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a d : Q → ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hstable : ∃ B : CoordRep ℂ Q (n • d), IsDimensionStable (leftEulerWeight a) B)
    (hnegative : eulerForm Q (fun v ↦ ((n • d) v : ℤ))
      (fun v ↦ ((n • d) v : ℤ)) < 0)
    (hLR : AllPositivePairsHaveLRRealizations ℂ Q) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a (n • d)) D) :
    eulerDegree (n • d) ≤
      1 + ((circ ℂ a (n • d) : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) := by
  classical
  have hD (c : Q → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) c hQ
  have hDop (c : Qᵒᵖ → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) c (isAcyclicBy_opposite hQ)
  obtain ⟨B, hB⟩ := exists_stable_of_stable_nsmul (by lia : 0 < n) hstable
  obtain ⟨he, hH⟩ := euler_hom_eq_zero_of_stable B hB
  obtain ⟨lam, mu, nu, hN, hM⟩ := hLR a d he hH
  have hdegree := stableReciprocalRayDegreeLowerBound_proved height hQ a d lam mu nu
    ⟨B, hB⟩ hM
  have hscale : eulerForm Q (fun v ↦ ((n • d) v : ℤ))
      (fun v ↦ ((n • d) v : ℤ)) =
      (n : ℤ) ^ 2 * eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (d v : ℤ)) := by
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [eulerForm_mul_left, eulerForm_mul_right]
    ring
  have hdneg : eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (d v : ℤ)) < 0 :=
    neg_of_mul_neg_right (by rwa [hscale] at hnegative) (sq_nonneg _)
  have hpos : 0 < circ ℂ a d := circ_pos_of_stable (hD a) B hB
  have hnotone : circ ℂ a d ≠ 1 := by
    intro h1
    have hf := reciprocalFultonAt_of_determinantalSpanning_acyclic hQ hD hDop a d h1
    have hz : lrDim lam.transpose mu.transpose nu.transpose = 0 := by
      apply lrDim_eq_zero_of_stretch_eq_one
      intro M hMpos
      rw [hM M hMpos]
      exact hf M (by lia)
    rw [hz, Nat.cast_zero] at hdegree
    lia
  have hbase : 2 ≤ circ ℂ a d := by lia
  have hsub : 1 ≤ circ ℂ a d - 1 := by lia
  have hbound := circ_ray_dimension_bound (hD a) hpos n
  have hlarge : 1 < circ ℂ a (n • d) := by nlinarith
  obtain ⟨_, hdrop, hncoeff⟩ := circ_divisor_strict_drop hQ (hD a) hn hpos hlarge
  have hunit : lrStretch lam.transpose mu.transpose nu.transpose 1 = circ ℂ a d := by
    simpa only [one_smul] using hM 1 le_rfl
  have hdim := hsmall lam.transpose mu.transpose nu.transpose
    (by rwa [hunit]) (by rwa [hunit])
  have hdim' : (lrDim lam.transpose mu.transpose nu.transpose : ℤ) ≤ D := by
    exact_mod_cast hdim
  have hn' : (n : ℤ) ≤ (circ ℂ a (n • d) : ℤ) - 1 := by
    have hk : 1 ≤ circ ℂ a (n • d) := by lia
    have hc : (n : ℤ) ≤ ((circ ℂ a (n • d) - 1 : ℕ) : ℤ) := by exact_mod_cast hncoeff
    rwa [Nat.cast_sub hk, Nat.cast_one] at hc
  have hn2 : (n : ℤ) ^ 2 ≤ ((circ ℂ a (n • d) : ℤ) - 1) ^ 2 := by
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith
  have hmul := mul_le_mul hn2 (by lia :
      -eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (d v : ℤ)) ≤ (D : ℤ) - 1)
    (le_of_lt (neg_pos.mpr hdneg)) (sq_nonneg ((circ ℂ a (n • d) : ℤ) - 1))
  unfold eulerDegree
  rw [hscale]
  nlinarith

/-- Large target degree excludes every nontrivial natural dimension divisor. -/
theorem primitiveDimension_of_large_degree {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (a b : Q → ℕ)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hnegative : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hLR : AllPositivePairsHaveLRRealizations ℂ Q) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree b) :
    IsPrimitiveDimension b := by
  have hb0 : b ≠ 0 := hstable.choose_spec.1
  refine ⟨hb0, ?_⟩
  rintro n ⟨d, rfl⟩
  by_contra hn
  have hn0 : n ≠ 0 := by intro hz; exact hb0 (by simp [hz])
  have hbound := degree_le_of_nontrivial_dimension_divisor hQ a d
    (by lia : 2 ≤ n) hstable hnegative hLR hsmall
  exact (not_lt_of_ge hbound) hlarge

end Quiver.RepSpace.Reduction
