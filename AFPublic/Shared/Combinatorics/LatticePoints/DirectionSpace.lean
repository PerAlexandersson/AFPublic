/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.RationalPolytope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The direction space of a rational polytope

The direction space `vectorSpan ℚ P.toSet` of a rational polytope is described by its tight
inequalities: a vector that is non-positive on every inequality tight at a point `x` of `P`
lies in it (the tangent lemma), and a linear form that is constant on `P` vanishes on it.

## Main declarations

* `RationalPolytope.exists_mem_forall_lt`: a point at which every inequality that is strict
  somewhere on `P` is strict.
* `RationalPolytope.mem_vectorSpan_of_tangent`: the tangent lemma.
* `RationalPolytope.linForm_eq_zero_of_mem_vectorSpan`: constant forms vanish on directions.
-/

public section

namespace RationalPolytope

variable {M : Type*} [Fintype M]

private theorem linForm_smul_add (x y : M → ℚ) (a : ℚ) (v : M → ℤ) :
    linForm (x + a • y) v = linForm x v + a * linForm y v := by
  simp [linForm_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem linForm_sum {ι : Type*} (s : Finset ι) (w : ι → ℚ) (z : ι → M → ℚ)
    (v : M → ℤ) : linForm (∑ i ∈ s, w i • z i) v = ∑ i ∈ s, w i * linForm (z i) v := by
  simp only [linForm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A point at which every inequality that is strict somewhere on `P` is strict. -/
theorem exists_mem_forall_lt (P : RationalPolytope M) (hne : P.toSet.Nonempty) :
    ∃ x ∈ P.toSet, ∀ r, (∃ y ∈ P.toSet, linForm y (P.A r) < P.b r) →
      linForm x (P.A r) < P.b r := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  rcases isEmpty_or_nonempty (Fin P.m) with hm | hm
  · exact ⟨x₀, hx₀, fun r => isEmptyElim r⟩
  have hex (s : Fin P.m) : ∃ y ∈ P.toSet, (∃ y ∈ P.toSet, linForm y (P.A s) < P.b s) →
      linForm y (P.A s) < P.b s := by
    by_cases h : ∃ y ∈ P.toSet, linForm y (P.A s) < P.b s
    · obtain ⟨y, hy, hlt⟩ := h
      exact ⟨y, hy, fun _ ↦ hlt⟩
    · exact ⟨x₀, hx₀, fun h' ↦ (h h').elim⟩
  choose z hz hzr using hex
  have hmpos : (0 : ℚ) < Fintype.card (Fin P.m) := by
    simpa using Fintype.card_pos (α := Fin P.m)
  set w : ℚ := 1 / (Fintype.card (Fin P.m) : ℚ) with hw
  have hw0 : 0 < w := by positivity
  have hwsum : ∑ _s : Fin P.m, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw]
    exact mul_one_div_cancel hmpos.ne'
  refine ⟨∑ s, w • z s, P.convex_toSet.sum_mem (fun _ _ => hw0.le) hwsum fun s _ => hz s, ?_⟩
  rintro r ⟨y, hy, hlt⟩
  have hr : linForm (z r) (P.A r) < P.b r := hzr r ⟨y, hy, hlt⟩
  rw [linForm_sum]
  calc ∑ s, w * linForm (z s) (P.A r) < ∑ _s : Fin P.m, w * (P.b r : ℚ) :=
        Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hz s r) hw0.le)
          ⟨r, Finset.mem_univ r, mul_lt_mul_of_pos_left hr hw0⟩
    _ = P.b r := by rw [← Finset.sum_mul, hwsum, one_mul]

/-- The **tangent lemma**: a vector that is non-positive on every inequality tight at a point of
`P` lies in the direction space of `P`. -/
theorem mem_vectorSpan_of_tangent (P : RationalPolytope M) {x c : M → ℚ} (hx : x ∈ P.toSet)
    (hc : ∀ r, linForm x (P.A r) = P.b r → linForm c (P.A r) ≤ 0) :
    c ∈ vectorSpan ℚ P.toSet := by
  have hrow : ∀ r, ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), ε * linForm c (P.A r) ≤
      P.b r - linForm x (P.A r) := by
    intro r
    have hxr : linForm x (P.A r) ≤ P.b r := hx r
    rcases hxr.lt_or_eq with hlt | heq
    · have h : ∀ᶠ ε in nhds (0 : ℚ), ε * linForm c (P.A r) < P.b r - linForm x (P.A r) := by
        have hcont : Continuous fun ε : ℚ => ε * linForm c (P.A r) := by fun_prop
        exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    · have h0 := hc r heq
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have : 0 < ε := hε
      rw [← heq, sub_self]
      nlinarith
  obtain ⟨ε, hε, hεp⟩ := ((Filter.eventually_all.2 hrow).and self_mem_nhdsWithin).exists
  have hεp : 0 < ε := hεp
  have hmem : x + ε • c ∈ P.toSet := by
    intro r
    have h1 := hε r
    have h2 : linForm (x + ε • c) (P.A r) = linForm x (P.A r) + ε * linForm c (P.A r) :=
      linForm_smul_add x c ε _
    change linForm (x + ε • c) (P.A r) ≤ P.b r
    linarith
  have hv : ε • c ∈ vectorSpan ℚ P.toSet := by
    have := vsub_mem_vectorSpan ℚ hmem hx
    simpa using this
  have := Submodule.smul_mem _ ε⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ hεp.ne', one_smul] at this

/-- A linear form that is constant on `P` vanishes on the direction space of `P`. -/
theorem linForm_eq_zero_of_mem_vectorSpan (P : RationalPolytope M) {c : M → ℚ}
    (hc : c ∈ vectorSpan ℚ P.toSet) {r : Fin P.m}
    (hr : ∀ y ∈ P.toSet, linForm y (P.A r) = P.b r) :
    linForm c (P.A r) = 0 := by
  let f : (M → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => linForm x (P.A r)
      map_add' := fun x y ↦ by simpa using linForm_smul_add x y 1 (P.A r)
      map_smul' := fun a x ↦ by simpa [linForm_apply] using linForm_smul_add 0 x a (P.A r) }
  have hspan : vectorSpan ℚ P.toSet ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0
    rw [map_sub]
    change linForm x (P.A r) - linForm y (P.A r) = 0
    rw [hr x hx, hr y hy, sub_self]
  exact hspan hc

end RationalPolytope
