/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveGaugeTwist
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice

/-!
# A primitive dimension admits a balanced generic integral character

## Main declarations

* `balancedWeightProjection`: integral projection to the balanced character lattice.
* `exists_balanced_generic_character`: avoids every proper subdimension wall at once.

Source: companion revision 6b849680, `sec:models`, generic perturbation preceding
`models-proposition-1`. Bezout framing makes each proper wall a nonzero integral linear
polynomial. Their finite product has a nonzero integral evaluation, so no rational
approximation or unproved hyperplane-avoidance provider is needed.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q]

/-- Project an integral character to the kernel of evaluation on b. -/
def balancedWeightProjection (b : Q → ℕ) (n x : Q → ℤ) : Q → ℤ :=
  x - weight x b • n

/-- The projection's value on every dimension, with its correction term retained. -/
theorem weight_balancedWeightProjection (b d : Q → ℕ) (n x : Q → ℤ) :
    weight (balancedWeightProjection b n x) d = weight x d - weight x b * weight n d := by
  simp only [balancedWeightProjection, weight, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- A balanced generic integral character exists for every primitive nonzero dimension. -/
theorem exists_balanced_generic_character (b : Q → ℕ) (hb : IsPrimitiveDimension b) :
    ∃ ν : Q → ℤ, weight ν b = 0 ∧
      ∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight ν d ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ := exists_primitive_framing b hb
  have hn' : weight n b = 1 := hn
  let D := {d : ∀ i, Fin (b i + 1) //
    (fun i ↦ (d i).val) ≠ 0 ∧ (fun i ↦ (d i).val) ≠ b}
  let coeff (d : D) (i : Q) : ℤ := (d.val i).val - weight n (fun j ↦ (d.val j).val) * b i
  have hcoeff (d : D) : coeff d ≠ 0 := by
    intro hz
    let t := weight n (fun j ↦ (d.val j).val)
    have hrel (i : Q) : ((d.val i).val : ℤ) = t * (b i : ℤ) := by
      have h := congrFun hz i
      change (d.val i).val - t * (b i : ℤ) = 0 at h
      linarith
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hb.1 (funext h)
    have hbi : (1 : ℤ) ≤ b i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hdi : ((d.val i).val : ℤ) ≤ b i := by exact_mod_cast Nat.le_of_lt_succ (d.val i).isLt
    have ht0 : 0 ≤ t := by nlinarith [hrel i, Int.natCast_nonneg (d.val i).val]
    have ht1 : t ≤ 1 := by nlinarith [hrel i]
    have ht : t = 0 ∨ t = 1 := by lia
    rcases ht with ht | ht
    · apply d.property.1
      ext j
      have h := hrel j
      rw [ht, zero_mul] at h
      change (d.val j).val = 0
      exact_mod_cast h
    · apply d.property.2
      ext j
      have h := hrel j
      rw [ht, one_mul] at h
      exact_mod_cast h
  let p (d : D) : MvPolynomial Q ℤ := ∑ i, MvPolynomial.C (coeff d i) * MvPolynomial.X i
  have hp (d : D) : p d ≠ 0 := by
    intro hz
    apply hcoeff d
    ext i
    have h := congrArg (MvPolynomial.eval (Pi.single i (1 : ℤ))) hz
    simpa [p, Pi.single_apply, Finset.sum_ite_eq', eq_comm] using h
  let P : MvPolynomial Q ℤ := ∏ d : D, p d
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ ↦ hp d)
  obtain ⟨x, hx⟩ : ∃ x : Q → ℤ, MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x ↦ by simpa using h x)
  refine ⟨balancedWeightProjection b n x, ?_, ?_⟩
  · rw [weight_balancedWeightProjection, hn', mul_one, sub_self]
  · intro d hdb hd0 hdbne
    let d' : D := ⟨fun i ↦ ⟨d i, Nat.lt_succ_of_le (hdb i)⟩, hd0, hdbne⟩
    have hpd : MvPolynomial.eval x (p d') ≠ 0 := by
      have hprod : ∏ c : D, MvPolynomial.eval x (p c) ≠ 0 := by simpa [P] using hx
      exact (Finset.prod_ne_zero_iff.mp hprod) d' (Finset.mem_univ d')
    have heval : MvPolynomial.eval x (p d') =
        weight (balancedWeightProjection b n x) d := by
      rw [weight_balancedWeightProjection]
      have hxd : (∑ i, (d i : ℤ) * x i) = weight x d := by
        unfold weight
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hxb : (∑ i, (b i : ℤ) * x i) = weight x b := by
        unfold weight
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        coeff, d', sub_mul, Finset.sum_sub_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hxd, hxb]
      ring
    exact heval ▸ hpd

end Quiver.RepSpace.Reduction
