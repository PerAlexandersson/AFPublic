/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveProduct.ChartMap
public import AFPublic.Shared.RingTheory.CurveProduct.FrameMap
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Evaluation of products of transported curve-chart elements -/

public section

namespace Derivation.LineFrame

variable {K F E R D : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K R] [Algebra K E] [Algebra K D] [Algebra F E] [Algebra R D]
  {n : ℕ} {A : Fin n → Subalgebra K F} {B : Subalgebra K R} {W : Subalgebra K E}

section

variable (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D) (η : E →ₐ[K] D)
  (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
  (hf : ∀ r, ∀ x ∈ W, f r x = η x)
  {y : ∀ r, A r →ₐ[K] K} {ρ : B →ₐ[K] K}
  (hy : ∀ r (a : A r), ∃ b : B, (b : R) = e r a ∧ ρ b = y r a)
  {g : ∀ r, chart (A r) W.toSubring →+* E} {h : chart B (W.map η).toSubring →+* D}
  (hg : ∀ r, EvaluatesAt (y r) (g r)) (hh : EvaluatesAt ρ h)
include he hf hy hg hh

/-- Evaluating a product of embedded factors gives the product of their evaluations. -/
theorem product_evaluation (z : Fin n → E) (hz : ∀ r, z r ∈ chart (A r) W.toSubring)
    (z' : chart B (W.map η).toSubring) (hz' : (z' : D) = ∏ r, f r (z r)) :
    η (∏ r, g r ⟨_, hz r⟩) = h z' := by
  let C := chart B (W.map η).toSubring
  have hm (r : Fin n) : f r (z r) ∈ C := by
    apply chart_map_mem (e r) (f r) η (he r) (hf r) _ (hz r)
    intro a ha
    obtain ⟨b, hb, _⟩ := hy r ⟨a, ha⟩
    exact hb ▸ b.property
  let v (r : Fin n) : C := ⟨f r (z r), hm r⟩
  have hv : z' = ∏ r, v r := by
    apply Subtype.ext
    change (z' : D) = C.subtype (∏ r, v r)
    rw [map_prod]
    exact hz'
  simp only [hv, map_prod]
  exact Finset.prod_congr rfl fun r _ ↦
    (evaluation_map (e r) (f r) η (he r) (hf r) (hy r) (hg r) hh ⟨_, hz r⟩ (v r) rfl).symm

/-- Pairings of products of transported frames specialize to the pairings of
the product of the specialized frames, with the corresponding indices. -/
theorem product_pairing {U : Subalgebra K E} (hu : U ≤ W)
    {G H : Fin n → LineFrame E} {C L : LineFrame D}
    (b : Fin C.n ≃ ((r : Fin n) → Fin (G r).n)) (d : Fin L.n ≃ ((r : Fin n) → Fin (H r).n))
    (hb : ∀ i, C.z i = ∏ r, f r ((G r).z (b i r)))
    (hd : ∀ j, L.w j = ∏ r, f r ((H r).w (d j r)))
    (hc : ∀ r, (G r).Compatible (H r) (chart (A r) U.toSubring))
    (hC : C.Compatible L (chart B (U.map η).toSubring))
    {P Q : LineFrame E} (a : Fin P.n ≃ ((r : Fin n) → Fin (G r).n))
    (c : Fin Q.n ≃ ((r : Fin n) → Fin (H r).n))
    (hp : ∀ i j, P.z i * Q.w j =
      ∏ r, g r ⟨_, chart_mono le_rfl hu ((hc r).1 (a i r) (c j r))⟩) :
    ∀ i j, (P.map η).z i * (Q.map η).w j =
      h ⟨_, chart_mono le_rfl (Subalgebra.map_mono hu)
        (hC.1 (b.symm (a i)) (d.symm (c j)))⟩ := by
  intro i j
  let z (r : Fin n) : E := (G r).z (a i r) * (H r).w (c j r)
  have hz (r : Fin n) : z r ∈ chart (A r) W.toSubring :=
    chart_mono le_rfl hu ((hc r).1 (a i r) (c j r))
  let z' : chart B (W.map η).toSubring :=
    ⟨_, chart_mono le_rfl (Subalgebra.map_mono hu) (hC.1 (b.symm (a i)) (d.symm (c j)))⟩
  have hz' : (z' : D) = ∏ r, f r (z r) := by
    change C.z (b.symm (a i)) * L.w (d.symm (c j)) = ∏ r, f r (z r)
    rw [hb, hd, ← Finset.prod_mul_distrib]
    simp only [z, Equiv.apply_symm_apply, map_mul]
  change η (P.z i) * η (Q.w j) = h z'
  rw [← map_mul, hp i j]
  exact product_evaluation e f η he hf hy hg hh z hz z' hz'

end

end Derivation.LineFrame
