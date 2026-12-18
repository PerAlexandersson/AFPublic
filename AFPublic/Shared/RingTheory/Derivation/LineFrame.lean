/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-! # Connections on invertible fractional ideals from finite presentations -/

public section

namespace Derivation

/-- A list of generators and a dual list whose products sum to one. -/
structure LineFrame (E : Type) [Field E] where
  n : ℕ
  w : Fin n → E
  z : Fin n → E
  unit : ∑ i, w i * z i = 1

namespace LineFrame

variable {E : Type} [Field E]

/-- The coefficient of the induced connection in a rational frame. -/
@[expose] def theta (A : LineFrame E) (D : Derivation ℤ E E) : E :=
  ∑ i, A.z i * D (A.w i)

/-- The generators in each presentation pair integrally with the dual
generators of the other presentation. -/
@[expose] def Compatible (A B : LineFrame E) (R : Subring E) : Prop :=
  (∀ i j, A.z i * B.w j ∈ R) ∧ (∀ j i, B.z j * A.w i ∈ R)

/-- The derivative of the identity decomposition. -/
theorem sum_dual (A : LineFrame E) (D : Derivation ℤ E E) :
    ∑ i, A.w i * D (A.z i) = -A.theta D := by
  have he := congrArg D A.unit
  simp only [map_sum, leibniz, smul_eq_mul, Finset.sum_add_distrib, map_one_eq_zero] at he
  exact eq_neg_of_add_eq_zero_left he

/-- The difference of connection coefficients has an expression in the
cross products alone, so it is defined over any common overlap. -/
theorem sub_theta (A B : LineFrame E) (D : Derivation ℤ E E) :
    B.theta D - A.theta D =
      ∑ j, ∑ i, (B.z j * A.w i) * D (A.z i * B.w j) := by
  have hj (j : Fin B.n) :
      ∑ i, (B.z j * A.w i) * D (A.z i * B.w j) =
        B.z j * D (B.w j) - B.w j * B.z j * A.theta D := by
    calc
      _ = ∑ i, (B.z j * D (B.w j) * (A.w i * A.z i) +
          B.w j * B.z j * (A.w i * D (A.z i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [leibniz, smul_eq_mul, smul_eq_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.unit,
          A.sum_dual, mul_one, mul_neg, sub_eq_add_neg]
  simp_rw [hj]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, B.unit, one_mul]
  rfl

theorem Compatible.sub_mem {A B : LineFrame E} {R : Subring E} (h : A.Compatible B R)
    {D : Derivation ℤ E E} (hd : ∀ a ∈ R, D a ∈ R) : B.theta D - A.theta D ∈ R := by
  rw [sub_theta]
  exact R.sum_mem fun j _ ↦ R.sum_mem fun i _ ↦ R.mul_mem (h.2 j i) (hd _ (h.1 i j))

end LineFrame

end Derivation
