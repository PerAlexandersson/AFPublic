/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.CycleInvariant
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Tactic

/-! # Coefficient weights from independent cycle-vertex rescalings -/

public section

namespace MvPolynomial

variable {I K : Type*} [Finite I] [Field K] [CharZero K]

/-- Compare coefficients under independent vertex rescalings. It suffices to use
the scalar two at one vertex, so no assertion about generic torus points is needed. -/
theorem hasCycleWeightZero_of_rescale_ratios (next : Equiv.Perm I)
    (f : MvPolynomial I K)
    (hf : ∀ scales : I → Kˣ, rescale (fun i ↦ (scales i : K) / scales (next i)) f = f) :
    HasCycleWeightZero next f := by
  classical
  let := Fintype.ofFinite I
  intro d hd i
  let two : Kˣ := Units.mk0 2 (by norm_num)
  let scales : I → Kˣ := fun j ↦ if j = next i then two else 1
  have he := congrArg (fun p : MvPolynomial I K ↦ p.coeff d) (hf scales)
  rw [coeff_rescale] at he
  have hp : (d.prod fun j n ↦ ((scales j : K) / scales (next j)) ^ n) =
      (2 : K) ^ d (next i) / 2 ^ d i := by
    rw [Finsupp.prod_fintype]
    · simp only [div_pow, Finset.prod_div_distrib]
      have hnext (j : I) : next j = next i ↔ j = i := next.injective.eq_iff
      simp [scales, two, hnext, apply_ite, ite_pow]
    · intro j
      exact pow_zero _
  rw [hp] at he
  have hpow : (2 : K) ^ d (next i) = 2 ^ d i := by
    have hratio : (2 : K) ^ d (next i) / 2 ^ d i = 1 :=
      mul_right_cancel₀ hd (he.trans (one_mul _).symm)
    exact (div_eq_one_iff_eq (pow_ne_zero _ (by norm_num))).mp hratio
  have hn : (2 : ℕ) ^ d (next i) = 2 ^ d i := by exact_mod_cast hpow
  have hd' := Nat.pow_right_injective (by decide : 2 ≤ 2) hn
  lia

end MvPolynomial
