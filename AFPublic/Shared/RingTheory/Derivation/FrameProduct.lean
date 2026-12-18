/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! # Connections on products of fractional lines -/

public section

namespace Derivation.LineFrame

private theorem product_unit {E : Type} [Field E] {n : ℕ} (G : Fin n → LineFrame E) :
    (∑ i : (r : Fin n) → Fin (G r).n, (∏ r, (G r).w (i r)) * (∏ r, (G r).z (i r))) = 1 := by
  calc
    _ = ∑ i : (r : Fin n) → Fin (G r).n, ∏ r, (G r).w (i r) * (G r).z (i r) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.prod_mul_distrib.symm
    _ = ∏ r, ∑ i, (G r).w i * (G r).z i :=
      (Fintype.prod_sum fun (r : Fin n) (i : Fin (G r).n) ↦ (G r).w i * (G r).z i).symm
    _ = 1 := by simp only [LineFrame.unit, Finset.prod_const_one]

private theorem product_theta {E : Type} [Field E] {n : ℕ} (G : Fin n → LineFrame E)
    (Y : Derivation ℤ E E) :
    (∑ i : (r : Fin n) → Fin (G r).n, (∏ r, (G r).z (i r)) * Y (∏ r, (G r).w (i r))) =
      ∑ r, (G r).theta Y := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, map_one_eq_zero, mul_zero, Finset.sum_const_zero,
      Fin.sum_univ_zero]
  | succ n ih =>
    let H (r : Fin n) := G r.succ
    let W (j : (r : Fin n) → Fin (H r).n) := ∏ r, (H r).w (j r)
    let Z (j : (r : Fin n) → Fin (H r).n) := ∏ r, (H r).z (j r)
    have hunit : ∑ j, W j * Z j = 1 := product_unit H
    have hθ : ∑ j, Z j * Y (W j) = ∑ r, (H r).theta Y := ih H
    rw [← (Fin.consEquiv fun r : Fin (n + 1) ↦ Fin (G r).n).sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    calc
      _ = ∑ i : Fin (G 0).n, ∑ j : (r : Fin n) → Fin (H r).n,
          (((G 0).w i * (G 0).z i) * (Z j * Y (W j)) +
            ((G 0).z i * Y ((G 0).w i)) * (W j * Z j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        let a := Fin.cons (α := fun r : Fin (n + 1) ↦ Fin (G r).n) i j
        change (∏ r, (G r).z (a r)) * Y (∏ r, (G r).w (a r)) = _
        unfold a
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change ((G 0).z i * Z j) * Y ((G 0).w i * W j) = _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      _ = ∑ i : Fin (G 0).n,
          (((G 0).w i * (G 0).z i) * (∑ r, (H r).theta Y) + (G 0).z i * Y ((G 0).w i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hθ, hunit, mul_one]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, (G 0).unit, one_mul, add_comm]
        rfl

/-- A product of finitely many frames has the product generators and dual generators,
and its connection is the sum of the factor connections. -/
theorem frame_product {E : Type} [Field E] {n : ℕ} (G : Fin n → LineFrame E) :
    ∃ (A : LineFrame E) (e : Fin A.n ≃ ((r : Fin n) → Fin (G r).n)),
      (∀ i, A.w i = ∏ r, (G r).w (e i r)) ∧ (∀ i, A.z i = ∏ r, (G r).z (e i r)) ∧
        ∀ Y : Derivation ℤ E E, A.theta Y = ∑ r, (G r).theta Y := by
  let I := (r : Fin n) → Fin (G r).n
  let e := (Fintype.equivFin I).symm
  let A : LineFrame E :=
    { n := Fintype.card I
      w := fun i ↦ ∏ r, (G r).w (e i r)
      z := fun i ↦ ∏ r, (G r).z (e i r)
      unit := (e.sum_comp fun i ↦ (∏ r, (G r).w (i r)) * (∏ r, (G r).z (i r))).trans
        (product_unit G) }
  exact ⟨A, e, fun _ ↦ rfl, fun _ ↦ rfl, fun Y ↦
    (e.sum_comp fun i ↦ (∏ r, (G r).z (i r)) * Y (∏ r, (G r).w (i r))).trans
      (product_theta G Y)⟩

end Derivation.LineFrame
