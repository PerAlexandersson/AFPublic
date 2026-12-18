/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveProduct.ChartMap
public import AFPublic.Shared.RingTheory.CurveProduct.FrameMap
import AFPublic.Shared.RingTheory.Derivation.FrameProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Product frames and denominators on a common chart -/

public section

namespace Derivation.LineFrame

variable {K E D : Type} [Field K] [Field E] [Field D] [Algebra K E] [Algebra K D]
  {n : ℕ}

/-- Transport the frames along the factor embeddings and take their product. -/
theorem mapped_product (f : Fin n → E →ₐ[K] D) (G : Fin n → LineFrame E) :
    ∃ (A : LineFrame D) (a : Fin A.n ≃ ((r : Fin n) → Fin (G r).n)),
      (∀ i, A.w i = ∏ r, f r ((G r).w (a i r))) ∧
      (∀ i, A.z i = ∏ r, f r ((G r).z (a i r))) := by
  obtain ⟨A, a, aw, az, _⟩ := frame_product (fun r ↦ (G r).map (f r))
  exact ⟨A, a, aw, az⟩

variable {F R : Type} [Field F] [Field R] [Algebra K F] [Algebra K R] [Algebra F E]
  [Algebra R D] {W : Subalgebra K E} {L : Fin n → Subalgebra K F} {B : Subalgebra K R}

/-- Compatibility on all factor charts gives compatibility of the transported product
frames on the common chart. -/
theorem mapped_compatible {G H : Fin n → LineFrame E} {A C : LineFrame D}
    (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D) (η : E →ₐ[K] D)
    (he : ∀ r x, f r (algebraMap F E x) = algebraMap R D (e r x))
    (hf : ∀ r, ∀ x ∈ W, f r x = η x) (hb : ∀ r, ∀ x ∈ L r, e r x ∈ B)
    (a : Fin A.n ≃ ((r : Fin n) → Fin (G r).n)) (b : Fin C.n ≃ ((r : Fin n) → Fin (H r).n))
    (aw : ∀ i, A.w i = ∏ r, f r ((G r).w (a i r)))
    (az : ∀ i, A.z i = ∏ r, f r ((G r).z (a i r)))
    (cw : ∀ j, C.w j = ∏ r, f r ((H r).w (b j r)))
    (cz : ∀ j, C.z j = ∏ r, f r ((H r).z (b j r)))
    (hc : ∀ r, (G r).Compatible (H r) (chart (L r) W.toSubring)) :
    A.Compatible C (chart B (W.map η).toSubring) := by
  have hm (r : Fin n) {z : E} (hz : z ∈ chart (L r) W.toSubring) :
      f r z ∈ chart B (W.map η).toSubring :=
    chart_map_mem (e r) (f r) η (he r) (hf r) (hb r) hz
  constructor
  · intro i j
    rw [az, cw, ← Finset.prod_mul_distrib]
    refine (chart B (W.map η).toSubring).prod_mem fun r _ ↦ ?_
    rw [← map_mul]
    exact hm r ((hc r).1 (a i r) (b j r))
  · intro j i
    rw [cz, aw, ← Finset.prod_mul_distrib]
    refine (chart B (W.map η).toSubring).prod_mem fun r _ ↦ ?_
    rw [← map_mul]
    exact hm r ((hc r).2 (b j r) (a i r))

/-- Products of the factor denominators and reference generators satisfy the
denominator conditions for the product frame. -/
theorem mapped_denominators {G : Fin n → LineFrame E} {A : LineFrame D}
    (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D) (η : E →ₐ[K] D)
    (he : ∀ r x, f r (algebraMap F E x) = algebraMap R D (e r x))
    (hf : ∀ r, ∀ x ∈ W, f r x = η x) (hb : ∀ r, ∀ x ∈ L r, e r x ∈ B)
    (a : Fin A.n ≃ ((r : Fin n) → Fin (G r).n))
    (aw : ∀ i, A.w i = ∏ r, f r ((G r).w (a i r)))
    (az : ∀ i, A.z i = ∏ r, f r ((G r).z (a i r)))
    (d u : Fin n → E) (hd : ∀ r, d r ∈ chart (L r) W.toSubring)
    (hw : ∀ r i, d r * ((G r).w i / u r) ∈ chart (L r) W.toSubring)
    (hz : ∀ r i, (G r).z i * u r ∈ chart (L r) W.toSubring) :
    (∏ r, f r (d r)) ∈ chart B (W.map η).toSubring ∧
      (∀ i, (∏ r, f r (d r)) * (A.w i / ∏ r, f r (u r)) ∈ chart B (W.map η).toSubring) ∧
      ∀ i, A.z i * (∏ r, f r (u r)) ∈ chart B (W.map η).toSubring := by
  let Q := chart B (W.map η).toSubring
  have hm (r : Fin n) {z : E} (hz : z ∈ chart (L r) W.toSubring) : f r z ∈ Q :=
    chart_map_mem (e r) (f r) η (he r) (hf r) (hb r) hz
  refine ⟨Q.prod_mem (fun r _ ↦ hm r (hd r)), ?_, ?_⟩
  · intro i
    rw [aw, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Q.prod_mem fun r _ ↦ ?_
    rw [← map_div₀, ← map_mul]
    exact hm r (hw r (a i r))
  · intro i
    rw [az, ← Finset.prod_mul_distrib]
    refine Q.prod_mem fun r _ ↦ ?_
    rw [← map_mul]
    exact hm r (hz r (a i r))

end Derivation.LineFrame
