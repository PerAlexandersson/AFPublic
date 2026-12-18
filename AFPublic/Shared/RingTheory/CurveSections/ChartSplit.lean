/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import AFPublic.Shared.RingTheory.Derivation.LineProjection
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Choose

/-! # Splitting functions on a curve after extension of the coefficient algebra -/

public section

namespace ParameterCurve.ReciprocalBounds

open Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra F E] {U V W : Subalgebra K E} {t : E}

/-- The scalar splitting persists over an arbitrary coefficient algebra. -/
theorem uniform_chart_split (h : ReciprocalBounds U V W t) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ B : Subalgebra K F, ∀ z ∈ chart B W.toSubring,
      ∃ a ∈ chart B U.toSubring, ∃ b ∈ chart B V.toSubring, z = a + t ^ m * b := by
  obtain ⟨N, hN⟩ := h.split
  refine ⟨N, fun m hm B z hz ↦ ?_⟩
  obtain ⟨I, _, a, u, he⟩ := chart_expansion B W.toSubring hz
  choose v hv w hw hu using fun i ↦ hN m hm (u i) (u i).property
  let c (i : I) := algebraMap F E (a i : F)
  have hc (R : Subring E) (i : I) : c i ∈ chart B R :=
    Subring.subset_closure (Or.inl ⟨_, (a i).property, rfl⟩)
  refine ⟨∑ i, c i * v i, (chart B U.toSubring).sum_mem fun i _ ↦
    (chart B U.toSubring).mul_mem (hc _ i) (Subring.subset_closure (Or.inr (hv i))),
    ∑ i, c i * w i, (chart B V.toSubring).sum_mem fun i _ ↦
      (chart B V.toSubring).mul_mem (hc _ i) (Subring.subset_closure (Or.inr (hw i))), ?_⟩
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hu, mul_add, mul_left_comm (c i) (t ^ m)]

/-- The scalar splitting persists over an arbitrary coefficient algebra. -/
theorem chart_split (h : ReciprocalBounds U V W t) (B : Subalgebra K F) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ chart B W.toSubring,
      ∃ a ∈ chart B U.toSubring, ∃ b ∈ chart B V.toSubring, z = a + t ^ m * b := by
  obtain ⟨N, hN⟩ := h.uniform_chart_split (F := F)
  exact ⟨N, fun m hm ↦ hN m hm B⟩

/-- One bound clears all the poles of finitely many transition coefficients
on the second chart, even when the coefficient ring is not a field. -/
theorem chart_clear (h : ReciprocalBounds U V W t) (B : Subalgebra K F)
    {I : Type} [Finite I] (x : I → E) (hx : ∀ i, x i ∈ chart B W.toSubring) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i, t⁻¹ ^ m * x i ∈ chart B V.toSubring := by
  choose J _ c u he using fun i ↦ chart_expansion B W.toSubring (hx i)
  choose n hn using fun i (j : J i) ↦ h.clear (u i j) (u i j).property
  obtain ⟨N, hN⟩ := (Set.finite_range fun p : Σ i, J i ↦ n p.1 p.2).bddAbove
  refine ⟨N, fun m hm i ↦ ?_⟩
  rw [he, Finset.mul_sum]
  refine (chart B V.toSubring).sum_mem fun j _ ↦ ?_
  rw [mul_left_comm]
  apply (chart B V.toSubring).mul_mem
  · exact Subring.subset_closure (Or.inl ⟨_, (c i j).property, rfl⟩)
  refine Subring.subset_closure (Or.inr ?_)
  have hle : n i j ≤ m := (hN (Set.mem_range_self ⟨i, j⟩)).trans hm
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  rw [hr, add_comm, pow_add, mul_assoc]
  exact V.mul_mem (V.pow_mem h.reciprocal r) (hn i j)

end ParameterCurve.ReciprocalBounds
