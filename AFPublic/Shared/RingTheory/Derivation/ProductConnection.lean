/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.EvaluatedProducts
public import AFPublic.Shared.RingTheory.Derivation.SplitVelocities
import AFPublic.Shared.RingTheory.Derivation.FrameProduct
import AFPublic.Shared.RingTheory.Derivation.SectionAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # The induced connection on the product line and on marked sections -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}

/-- On the product the two connection coefficients differ by the sum of the
individual differences. We keep the indices for comparison under base change. -/
theorem product_pair (G H : Fin n → LineFrame E) {U V W : Subring E}
    (hg : ∀ r, (G r).Compatible (G r) U) (hh : ∀ r, (H r).Compatible (H r) V)
    (hc : ∀ r, (G r).Compatible (H r) W) :
    ∃ (A B : LineFrame E) (e : Fin A.n ≃ ((r : Fin n) → Fin (G r).n))
      (d : Fin B.n ≃ ((r : Fin n) → Fin (H r).n)),
      A.Compatible A U ∧ B.Compatible B V ∧ A.Compatible B W ∧
      (∀ i, A.w i = ∏ r, (G r).w (e i r)) ∧ (∀ i, A.z i = ∏ r, (G r).z (e i r)) ∧
      (∀ j, B.w j = ∏ r, (H r).w (d j r)) ∧ (∀ j, B.z j = ∏ r, (H r).z (d j r)) ∧
      ∀ Y : Derivation ℤ E E, B.theta Y - A.theta Y =
        ∑ r, ((H r).theta Y - (G r).theta Y) := by
  obtain ⟨A, e, aw, az, ha⟩ := frame_product G
  obtain ⟨B, d, bw, bz, hb⟩ := frame_product H
  have ga (i j) : A.z i * A.w j ∈ U := by
    rw [az, aw, ← Finset.prod_mul_distrib]
    exact U.prod_mem fun r _ ↦ (hg r).1 _ _
  have gb (i j) : B.z i * B.w j ∈ V := by
    rw [bz, bw, ← Finset.prod_mul_distrib]
    exact V.prod_mem fun r _ ↦ (hh r).1 _ _
  refine ⟨A, B, e, d, ⟨ga, ga⟩, ⟨gb, gb⟩, ⟨?_, ?_⟩, aw, az, bw, bz, ?_⟩
  · intro i j
    rw [az, bw, ← Finset.prod_mul_distrib]
    exact W.prod_mem fun r _ ↦ (hc r).1 _ _
  · intro j i
    rw [bz, aw, ← Finset.prod_mul_distrib]
    exact W.prod_mem fun r _ ↦ (hc r).2 _ _
  intro Y
  rw [ha, hb, Finset.sum_sub_distrib]

variable {U V : Subalgebra K E} {p : U →ₐ[K] K} {t : E} {A B : LineFrame E}

/-- A section of the twist by the pole divisor of the parameter, vanishing at
the mark. We test regularity and vanishing against every dual generator. -/
@[expose] def MarkedSection (A B : LineFrame E) (U V : Subalgebra K E)
    (p : U →ₐ[K] K) (t : E) (m : ℕ) (x : E) : Prop :=
  (∃ h : ∀ i, A.z i * x ∈ U, ∀ i, p ⟨_, h i⟩ = 0) ∧
    ∀ j, B.z j * (t⁻¹ ^ m * x) ∈ V

/-- One scalar correction works simultaneously for the full marked section space
and for every twist. -/
theorem marked_connection {k : Type} [Field k] [Algebra k K] {X : Derivation k K K}
    {Y : Derivation ℤ E E} (hY : CurveVelocity U V p t X Y)
    (ga : A.Compatible A U.toSubring) (gb : B.Compatible B V.toSubring)
    (hs : ∃ a ∈ U, ∃ b ∈ V, a + b = B.theta Y - A.theta Y) :
    ∃ c : E, c - A.theta Y ∈ U ∧ c - B.theta Y ∈ V ∧
      ∀ (m : ℕ) (x : E), MarkedSection A B U V p t m x →
        MarkedSection A B U V p t m (Y x - c * x) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  let c := A.theta Y + a
  have hc : c - A.theta Y ∈ U := by simpa only [c, add_sub_cancel_left] using ha
  have hd : c - B.theta Y ∈ V := by
    rw [show c - B.theta Y = -b by unfold c; linear_combination hab]
    exact V.neg_mem hb
  refine ⟨c, hc, hd, ?_⟩
  rintro m x ⟨⟨hx, hx0⟩, hx'⟩
  have hp (z : U) (hz : p z = 0) : p ⟨Y z, hY.first _ z.property⟩ = 0 := by
    rw [hY.marked, hz, map_zero]
  refine ⟨⟨section_action ga hY.first hc hx,
    marked_action ga hY.first hc hx p.toRingHom hp hx0⟩, ?_⟩
  have he : Y (t⁻¹ ^ m * x) - c * (t⁻¹ ^ m * x) = t⁻¹ ^ m * (Y x - c * x) := by
    rw [leibniz, leibniz_pow, leibniz_inv, hY.parameter, smul_zero, smul_zero, smul_zero,
      smul_eq_mul]
    ring
  rw [← he]
  exact section_action gb hY.second hd hx'

/-- At a moving point where the chosen diagonal entry is a unit the connection
has the required local expression in the corresponding dual coordinate. -/
theorem local_connection {R : Subring E} {Y : Derivation ℤ E E}
    (ga : A.Compatible A R) (hy : ∀ z ∈ R, Y z ∈ R) {c : E} (hc : c - A.theta Y ∈ R)
    (i : Fin A.n) (hi : A.z i * A.w i ≠ 0) (hu : (A.z i * A.w i)⁻¹ ∈ R) :
    ∃ r ∈ R, ∀ x : E, A.z i * (Y x - c * x) = Y (A.z i * x) + r * (A.z i * x) := by
  let a := A.z i * A.w i
  let b := A.z i * (Y (A.w i) - c * A.w i) - Y a
  have hb : b ∈ R := R.sub_mem
    (section_action ga hy hc (fun j ↦ ga.1 j i) i) (hy _ (ga.1 i i))
  refine ⟨b * a⁻¹, R.mul_mem hb hu, fun x ↦ ?_⟩
  apply mul_right_cancel₀ (show a ≠ 0 from hi)
  rw [add_mul, mul_assoc (b * a⁻¹), mul_comm (A.z i * x) a,
    ← mul_assoc (b * a⁻¹) a, mul_assoc b, inv_mul_cancel₀ (show a ≠ 0 from hi), mul_one]
  unfold b a
  simp only [leibniz, smul_eq_mul]
  ring

/-- The transition of the product frame is the sum of the factor transitions.
The specialized pair and all coordinate identifications are independent of the velocity. -/
theorem product_transition {F : Type} [Field F] [Algebra K F] [Algebra F E]
    {W : Subalgebra K E} (hu : U ≤ W) (hv : V ≤ W)
    (L : Fin n → Subalgebra K F) (G H : Fin n → LineFrame E)
    (g : ∀ r, (G r).Compatible (G r) (chart (L r) U.toSubring))
    (h : ∀ r, (H r).Compatible (H r) (chart (L r) V.toSubring))
    (c : ∀ r, (G r).Compatible (H r) (chart (L r) W.toSubring))
    (y : ∀ r, L r →ₐ[K] K) (f : ∀ r, chart (L r) W.toSubring →+* E)
    (hf : ∀ r, EvaluatesAt (y r) (f r)) :
    ∃ (A B : LineFrame E) (e : Fin A.n ≃ ((r : Fin n) → Fin (G r).n))
      (d : Fin B.n ≃ ((r : Fin n) → Fin (H r).n)),
      A.Compatible A U.toSubring ∧ B.Compatible B V.toSubring ∧ A.Compatible B W.toSubring ∧
      (∀ i j, A.z i * A.w j =
        ∏ r, f r ⟨_, chart_mono le_rfl hu ((g r).1 (e i r) (e j r))⟩) ∧
      (∀ i j, B.z i * B.w j =
        ∏ r, f r ⟨_, chart_mono le_rfl hv ((h r).1 (d i r) (d j r))⟩) ∧
      (∀ i j, A.z i * B.w j = ∏ r, f r ⟨_, (c r).1 (e i r) (d j r)⟩) ∧
      (∀ j i, B.z j * A.w i = ∏ r, f r ⟨_, (c r).2 (d j r) (e i r)⟩) ∧
      ∀ Y : Derivation ℤ E E, B.theta Y - A.theta Y =
        ∑ r, transitionValue (c r) (f r) Y := by
  choose P Q u v hp hq hpq pp qq pq qp ht using
    fun r ↦ evaluated_products (hf r) hu hv (g r) (h r) (c r)
  obtain ⟨A, B, e, d, ga, gb, gc, aw, az, bw, bz, hdiff⟩ := product_pair P Q hp hq hpq
  refine ⟨A, B, e.trans (Equiv.piCongrRight u), d.trans (Equiv.piCongrRight v),
    ga, gb, gc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [az, aw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ pp r _ _
  · intro i j
    rw [bz, bw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ qq r _ _
  · intro i j
    rw [az, bw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ pq r _ _
  · intro j i
    rw [bz, aw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ qp r _ _
  intro Y
  rw [hdiff]
  simp only [ht]

/-- For the fixed product point, choose frames independently of the velocity.
The splitting from the projected equations then acts on every marked section. -/
theorem product_connection {F : Type} [Field F] [Algebra K F] [Algebra F E]
    {W : Subalgebra K E} (hu : U ≤ W) (hv : V ≤ W)
    (L : Fin n → Subalgebra K F) (G H : Fin n → LineFrame E)
    (g : ∀ r, (G r).Compatible (G r) (chart (L r) U.toSubring))
    (h : ∀ r, (H r).Compatible (H r) (chart (L r) V.toSubring))
    (c : ∀ r, (G r).Compatible (H r) (chart (L r) W.toSubring))
    (y : ∀ r, L r →ₐ[K] K) (f : ∀ r, chart (L r) W.toSubring →+* E)
    (hf : ∀ r, EvaluatesAt (y r) (f r)) (p : U →ₐ[K] K) (t : E) :
    ∃ (A B : LineFrame E) (e : Fin A.n ≃ ((r : Fin n) → Fin (G r).n))
      (d : Fin B.n ≃ ((r : Fin n) → Fin (H r).n)),
      A.Compatible A U.toSubring ∧ B.Compatible B V.toSubring ∧ A.Compatible B W.toSubring ∧
      (∀ i j, A.z i * A.w j =
        ∏ r, f r ⟨_, chart_mono le_rfl hu ((g r).1 (e i r) (e j r))⟩) ∧
      (∀ i j, B.z i * B.w j =
        ∏ r, f r ⟨_, chart_mono le_rfl hv ((h r).1 (d i r) (d j r))⟩) ∧
      (∀ i j, A.z i * B.w j = ∏ r, f r ⟨_, (c r).1 (e i r) (d j r)⟩) ∧
      (∀ j i, B.z j * A.w i = ∏ r, f r ⟨_, (c r).2 (d j r) (e i r)⟩) ∧
      ∀ (k : Type) [Field k] [Algebra k K] (X : Derivation k K K) (Y : Derivation ℤ E E),
        CurveVelocity U V p t X Y →
        (∃ a ∈ U, ∃ b ∈ V, a + b = ∑ r, transitionValue (c r) (f r) Y) →
        ∃ z : E, z - A.theta Y ∈ U ∧ z - B.theta Y ∈ V ∧
          ∀ (m : ℕ) (x : E), MarkedSection A B U V p t m x →
            MarkedSection A B U V p t m (Y x - z * x) := by
  obtain ⟨A, B, e, d, ga, gb, gc, ha, hb, hab, hba, ht⟩ :=
    product_transition hu hv L G H g h c y f hf
  refine ⟨A, B, e, d, ga, gb, gc, ha, hb, hab, hba, ?_⟩
  intro k _ _ X Y hY hs
  apply marked_connection hY ga gb
  rwa [ht]

end Derivation.LineFrame
