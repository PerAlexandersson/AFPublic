/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import AFPublic.Shared.RingTheory.Derivation.ConstantWronskian
import AFPublic.Shared.LinearAlgebra.Matrix.PrimitiveKernelDegree
import AFPublic.Shared.RingTheory.MvPolynomial.LinearDerivation
import Mathlib.Tactic

/-!
# A degree bound from equations along a fiber

We differentiate a single relation with polynomial weights. The derivations
fix the weights and raise degree by at most one on coefficients. Independence
over their common constants gives a full set of bounded-degree equations.
-/

public section

namespace MvPolynomial

variable {F σ : Type} [Field F] {n : ℕ}

local notation "P" => MvPolynomial σ F
local notation "L" => FractionRing P
local notation "ι" => algebraMap P L

/-- After omitting the first section, the evaluations are independent over
the common constants of derivations that fix the polynomial weights. -/
@[expose] def FiberIndependent (k : Type) [Field k] [Algebra k F]
    (x : Fin (n + 1) → F) (w : Fin (n + 1) → P) : Prop :=
  ∃ (δ : Type) (D : δ → Derivation k L L),
    (∀ j (a : F), ∃ q : P, q.totalDegree ≤ 1 ∧ D j (ι (C a)) = ι q) ∧
    (∀ j (i : σ), D j (ι (X i)) = 0) ∧
    (∀ j i, D j (ι (w i)) = 0) ∧
    ∀ c : Fin n → L, (∀ j i, D j (c i) = 0) →
      ∑ i, ι (C (x i.succ)) * c i = 0 → ∀ i, c i = 0

variable {k δ : Type} [Field k] [Algebra k F]

private theorem degree_of_iterates
    (x : Fin (n + 1) → F) (w : Fin (n + 1) → P) (hw : w 0 ≠ 0)
    (hg : ∀ f, (∀ i, f ∣ w i) → IsUnit f)
    (he : ∑ i, C (x i) * w i = 0)
    (D : δ → Derivation k L L)
    (hc : ∀ j (a : F), ∃ q : P, q.totalDegree ≤ 1 ∧ D j (ι (C a)) = ι q)
    (hx : ∀ j (i : σ), D j (ι (X i)) = 0)
    (hfix : ∀ j i, D j (ι (w i)) = 0)
    (t : Fin n → List δ) (ht : ∀ i, (t i).length ≤ i.val)
    (hd : (Matrix.of fun i j : Fin n =>
      (t i).foldr (fun a z => D a z) (ι (C (x j.succ)))).det ≠ 0) :
    ∀ i, (w i).totalDegree ≤ n.choose 2 := by
  classical
  choose q hq hD using fun (i : Fin n) (j : Fin (n + 1)) =>
    exists_polynomial_iterate D hc hx (t i) (x j)
  let M := Matrix.of q
  have he' : ∑ i, ι (C (x i)) * ι (w i) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using congrArg ι he
  have hsum : ∑ i : Fin n, i.val = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id, Nat.choose_two_right]
  rw [← hsum]
  refine Matrix.totalDegree_le_of_primitive_kernel_rows M w hw hg ?_ ?_ Fin.val
    (fun i j => (hq i j).trans (ht i))
  · intro j
    apply IsFractionRing.injective P L
    rw [map_sum, map_zero]
    simp only [map_mul, M, Matrix.of_apply, ← hD]
    exact iterate_pairing_eq_zero D _ _ hfix he' (t j)
  · intro hz
    apply hd
    have hm : (Matrix.of fun i j : Fin n =>
        (t i).foldr (fun a z => D a z) (ι (C (x j.succ)))) =
        (M.submatrix id Fin.succ).map ι := by
      ext i j
      exact hD i j.succ
    rw [hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]

/-- The derivative rows have degrees at most 0 through n - 1. Adding these
bounds gives the degree of a maximal minor as an upper bound. -/
theorem FiberIndependent.totalDegree_le_choose_two {x : Fin (n + 1) → F} {w : Fin (n + 1) → P}
    (hi : FiberIndependent k x w) (hw : w 0 ≠ 0)
    (hg : ∀ f, (∀ i, f ∣ w i) → IsUnit f)
    (he : ∑ i, C (x i) * w i = 0) : ∀ i, (w i).totalDegree ≤ n.choose 2 := by
  obtain ⟨δ, D, hc, hx, hfix, hli⟩ := hi
  obtain ⟨t, ht, hd⟩ := Derivation.exists_det_iterated_ne_zero_of_order_le D
    (fun i : Fin n => ι (C (x i.succ))) hli
  exact degree_of_iterates x w hw hg he D hc hx hfix t ht hd

/-- A primitive polynomial vector in the kernel of the evaluation row has
bounded degree if the remaining entries are independent along the fiber. -/
theorem FiberIndependent.totalDegree_le {x : Fin (n + 1) → F} {w : Fin (n + 1) → P}
    (hi : FiberIndependent k x w) (hw : w 0 ≠ 0)
    (hg : ∀ f, (∀ i, f ∣ w i) → IsUnit f)
    (he : ∑ i, C (x i) * w i = 0) : ∀ i, (w i).totalDegree ≤ n * n := by
  intro i
  refine (hi.totalDegree_le_choose_two hw hg he i).trans ?_
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

end MvPolynomial
