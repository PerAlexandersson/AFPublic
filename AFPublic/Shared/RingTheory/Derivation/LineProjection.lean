/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic

/-! # Projecting a connection difference to the coefficient field -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

/-- Extend the constants of a curve chart by the coefficient ring `A`. -/
@[expose] def chart (A : Subalgebra k F) (W : Subring E) : Subring E :=
  Subring.closure ((algebraMap F E '' (A : Set F)) ∪ (W : Set E))

variable (W : Subring E)

private theorem chart_span {r : E} (hr : r ∈ chart (⊤ : Subalgebra k F) W) :
    r ∈ Submodule.span F (W : Set E) := by
  have he : chart (⊤ : Subalgebra k F) W ≤
      (Algebra.adjoin F (W : Set E)).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, _, rfl⟩ | h)
    · exact (Algebra.adjoin F (W : Set E)).algebraMap_mem a
    · exact Algebra.subset_adjoin h
  have hm : r ∈ (Algebra.adjoin F (W : Set E)).toSubmodule := he hr
  rwa [Algebra.adjoin_eq_span, show (W : Set E) = (W.toSubmonoid : Set E) from rfl,
    Submonoid.closure_eq] at hm

/-- Differentiation of coefficients preserves the scalar extension of a chart. -/
theorem mem_chart_deriv {X : Derivation ℤ F F} {Y : Derivation ℤ E E}
    (he : ∀ a, Y (algebraMap F E a) = algebraMap F E (X a))
    (hz : ∀ w ∈ W, Y w = 0)
    (r : E) (hr : r ∈ chart (⊤ : Subalgebra k F) W) :
    Y r ∈ chart (⊤ : Subalgebra k F) W := by
  let S := chart (⊤ : Subalgebra k F) W
  induction hr using Subring.closure_induction with
  | mem z h =>
    rcases h with ⟨a, _, rfl⟩ | h
    · rw [he]
      exact Subring.subset_closure (Or.inl ⟨X a, trivial, rfl⟩)
    · rw [hz z h]
      exact S.zero_mem
  | zero => rw [map_zero]; exact S.zero_mem
  | one => rw [map_one_eq_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact S.neg_mem hx
  | mul x y hx hy hd hf =>
    rw [leibniz, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem hx hf) (S.mul_mem hy hd)

/-- A functional on the constant overlap commutes with the derivations
of the coefficient field after scalar extension. -/
theorem project_deriv (p : E →ₗ[F] F) (hp : ∀ w ∈ W, ∃ c : k, p w = algebraMap k F c)
    {X : Derivation ℤ F F} (hX : X ∈ relative k F) {Y : Derivation ℤ E E}
    (he : ∀ a, Y (algebraMap F E a) = algebraMap F E (X a))
    (hz : ∀ w ∈ W, Y w = 0)
    (r : E) (hr : r ∈ chart (⊤ : Subalgebra k F) W) :
    X (p r) = p (Y r) := by
  have hm := chart_span W hr
  clear hr
  induction hm using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c, hc⟩ := hp w hw
    rw [hc, (mem_relative _).mp hX, hz w hw, map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a w _ hw =>
    rw [LinearMap.map_smul, smul_eq_mul, leibniz, hw, Algebra.smul_def a w, leibniz, he,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm w, ← Algebra.smul_def, ← Algebra.smul_def,
      map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [smul_eq_mul, mul_comm]

/-- An overlap projection annihilating the constant chart also annihilates
all sections of its scalar extension. -/
theorem project_zero (p : E →ₗ[F] F) (hp : ∀ w ∈ W, p w = 0)
    {r : E} (hr : r ∈ chart (⊤ : Subalgebra k F) W) : p r = 0 := by
  have hm := chart_span W hr
  clear hr
  induction hm using Submodule.span_induction with
  | mem w hw => exact hp w hw
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a w _ hw => rw [LinearMap.map_smul, hw, smul_zero]

end Derivation.LineFrame
