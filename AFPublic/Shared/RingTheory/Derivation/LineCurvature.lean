/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Tactic.Ring

/-! # The curvature of a line frame is regular -/

public section

namespace Derivation.LineFrame

/-- The curvature expression lies in any subring on which the frame is compatible
and both derivations act. -/
theorem curvature_mem {E : Type} [Field E] (A : LineFrame E) (R : Subring E)
    (ha : A.Compatible A R) (X Y : Derivation ℤ E E)
    (hx : ∀ a ∈ R, X a ∈ R) (hy : ∀ a ∈ R, Y a ∈ R) :
    X (A.theta Y) - Y (A.theta X) - A.theta ⁅X, Y⁆ ∈ R := by
  have hz (D : Derivation ℤ E E) (i : Fin A.n) :
      (∑ j, A.z j * D (A.w j * A.z i)) = D (A.z i) + A.z i * A.theta D := by
    calc
      _ = ∑ j, ((A.w j * A.z j) * D (A.z i) + A.z i * (A.z j * D (A.w j))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [leibniz, smul_eq_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, A.unit, one_mul, theta]
  have hw (D : Derivation ℤ E E) (i : Fin A.n) :
      (∑ j, A.w j * D (A.z j * A.w i)) = D (A.w i) - A.w i * A.theta D := by
    calc
      _ = ∑ j, ((A.w j * A.z j) * D (A.w i) + A.w i * (A.w j * D (A.z j))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [leibniz, smul_eq_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, A.unit, A.sum_dual,
          one_mul, mul_neg, sub_eq_add_neg]
  have hpair (D D' : Derivation ℤ E E) :
      (∑ i, (D (A.z i) + A.z i * A.theta D) * (D' (A.w i) - A.w i * A.theta D')) =
        (∑ i, D (A.z i) * D' (A.w i)) + A.theta D * A.theta D' := by
    calc
      _ = ∑ i, (D (A.z i) * D' (A.w i) + A.theta D * (A.z i * D' (A.w i)) -
          A.theta D' * (A.w i * D (A.z i)) - (A.theta D * A.theta D') * (A.w i * A.z i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, A.sum_dual, A.unit, mul_one]
        change (∑ i, D (A.z i) * D' (A.w i)) + A.theta D * A.theta D' -
          A.theta D' * (-A.theta D) - A.theta D * A.theta D' = _
        ring
  have hreg (D D' : Derivation ℤ E E) (hD : ∀ a ∈ R, D a ∈ R)
      (hD' : ∀ a ∈ R, D' a ∈ R) :
      (∑ i, D (A.z i) * D' (A.w i)) + A.theta D * A.theta D' ∈ R := by
    rw [← hpair D D']
    refine R.sum_mem fun i _ ↦ ?_
    rw [← hz, ← hw, Finset.sum_mul]
    refine R.sum_mem fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine R.sum_mem fun l _ ↦ ?_
    have hj : D (A.w j * A.z i) ∈ R := hD _ (by rw [mul_comm]; exact ha.1 i j)
    have hl : D' (A.z l * A.w i) ∈ R := hD' _ (ha.1 l i)
    rw [show (A.z j * D (A.w j * A.z i)) * (A.w l * D' (A.z l * A.w i)) =
      (A.z j * A.w l) * (D (A.w j * A.z i) * D' (A.z l * A.w i)) by ring]
    exact R.mul_mem (ha.1 j l) (R.mul_mem hj hl)
  have hcurl : X (A.theta Y) - Y (A.theta X) - A.theta ⁅X, Y⁆ =
      (∑ i, X (A.z i) * Y (A.w i)) - ∑ i, Y (A.z i) * X (A.w i) := by
    simp only [theta, map_sum, leibniz, smul_eq_mul, commutator_apply,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, mul_comm]
    ring
  rw [hcurl]
  convert R.sub_mem (hreg X Y hx hy) (hreg Y X hy hx) using 1
  ring

end Derivation.LineFrame
