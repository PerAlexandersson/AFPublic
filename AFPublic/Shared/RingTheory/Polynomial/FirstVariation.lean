/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! # Evaluation at a square-zero parameter -/

public section

namespace Polynomial

variable {k : Type} [Field k]

/-- Evaluating at the unit of the square-zero summand retains the constant
and linear coefficients. -/
theorem aeval_inr_one_eq (p : Polynomial k) :
    aeval (R := k) (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) p =
      (⟨p.coeff 0, p.coeff 1⟩ : TrivSqZeroExt k k) := by
  let e : TrivSqZeroExt k k := TrivSqZeroExt.inr 1
  change aeval (R := k) e p = _
  have he : e ^ 2 = 0 := by simp [e, pow_two]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    let u : TrivSqZeroExt k k := ⟨p.coeff 0, p.coeff 1⟩
    let w : TrivSqZeroExt k k := ⟨q.coeff 0, q.coeff 1⟩
    have hsum : aeval (R := k) e (p + q) = u + w :=
      (map_add (aeval (R := k) e) p q).trans
        (congrArg₂ (fun r s : TrivSqZeroExt k k ↦ r + s) hp hq)
    refine hsum.trans (TrivSqZeroExt.ext ?_ ?_)
    · exact (TrivSqZeroExt.fst_add u w).trans (coeff_add p q 0).symm
    · exact (TrivSqZeroExt.snd_add u w).trans (coeff_add p q 1).symm
  | monomial n a =>
    rw [aeval_monomial]
    change (TrivSqZeroExt.inl a : TrivSqZeroExt k k) * e ^ n = _
    rcases n with _ | _ | n
    · apply TrivSqZeroExt.ext <;> simp
    · apply TrivSqZeroExt.ext <;> simp [e]
    · have hpow : e ^ (n + 2) = 0 := by rw [pow_add, he, mul_zero]
      change (TrivSqZeroExt.inl a : TrivSqZeroExt k k) * e ^ (n + 2) = _
      rw [hpow, mul_zero]
      apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem aeval_inr_one_C_add_X_mul_C (x v : k) :
    aeval (R := k) (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) (C x + X * C v) =
      (⟨x, v⟩ : TrivSqZeroExt k k) := by
  rw [aeval_inr_one_eq]
  have h : (X * C v).coeff 1 = v := (coeff_X_mul (C v) 0).trans coeff_C_zero
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mk, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
  · simp only [TrivSqZeroExt.snd_mk, coeff_add, coeff_C_succ, h, zero_add]

end Polynomial
