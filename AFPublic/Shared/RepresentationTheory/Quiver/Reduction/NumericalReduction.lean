/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GraphBounds
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import Mathlib.Tactic

/-!
# Numerical consequences of a repeated stable factor

## Main declarations

* `incidentDegree_ge_two`: strong connectivity and negative Euler supply the degree condition.
* `repeated_factor_bound`: the numerical conclusion of companion `reduction-theorem-2`.

The slice comparison and the generalized Fulton degree-zero statement are explicit inputs.
-/

public section

namespace Quiver.RepSpace.Reduction

open Finset

variable {I : Type*} [Fintype I]

/-- The excluded one-vertex/no-loop case is handled by negative self-Euler. -/
theorem incidentDegree_ge_two (h : I → I → ℤ) (m : I → ℤ)
    (hh : ∀ i j, 0 ≤ h i j) (hc : CutStronglyConnected (fun i j ↦ 0 < h i j))
    (hq : localEuler h m < 0) : ∀ i, 2 ≤ incidentDegree h i := by
  classical
  intro i
  by_cases hj : ∃ j, j ≠ i
  · obtain ⟨j, hj⟩ := hj
    have hs : ({i} : Finset I) ≠ univ := fun he ↦
      hj (mem_singleton.mp (he.symm ▸ mem_univ j))
    obtain ⟨a, ha, b, _, hab⟩ := hc {i} (singleton_nonempty i) hs
    have hai : a = i := mem_singleton.mp ha
    subst a
    have ht : (univ.erase i : Finset I).Nonempty := ⟨j, by simp [hj]⟩
    have ht' : (univ.erase i : Finset I) ≠ univ := by
      intro he
      have : i ∈ (univ.erase i : Finset I) := he.symm ▸ mem_univ i
      simp at this
    obtain ⟨a, _, b', hb', hab'⟩ := hc (univ.erase i) ht ht'
    have hbi : b' = i := by simpa using hb'
    subst b'
    have ho := single_le_sum (fun j _ ↦ hh i j) (mem_univ b)
    have hi := single_le_sum (fun j _ ↦ hh j i) (mem_univ a)
    unfold incidentDegree
    lia
  · have hall : (univ : Finset I) = {i} := by
      ext j
      have : j = i := by by_contra hn; exact hj ⟨j, hn⟩
      simp [this]
    simp only [localEuler, hall, sum_singleton] at hq
    have hp : 1 ≤ h i i := by
      by_contra hn
      have : 0 ≤ -(h i i) * m i ^ 2 := mul_nonneg (by lia) (sq_nonneg _)
      nlinarith [sq_nonneg (m i)]
    simpa [incidentDegree, hall] using (show 2 ≤ h i i + h i i by lia)

/-- Integer formulation of the complete graph/degree argument.
`d` is the reciprocal LR degree at the one-copy coefficient `k₀`.
The Fulton input is needed only at coefficient one. -/
theorem repeated_factor_bound (h : I → I → ℤ) (m : I → ℤ)
    (M k k₀ d D r : ℤ) (hh : ∀ i j, 0 ≤ h i j)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ M)
    (hc : CutStronglyConnected (fun i j ↦ 0 < h i j))
    (hq : localEuler h m < 0) (hr : r = 1 - localEuler h m)
    (hM : 2 ≤ M) (hcoeff : M ≤ k - k₀ + 1) (hk₀ : 0 < k₀)
    (hslice : cycleDimension h ≤ d) (hFulton : k₀ = 1 → d = 0)
    (hsmall : k₀ < k → d ≤ D) :
    2 ≤ k₀ ∧ k₀ < k ∧ M ≤ k - 1 ∧ r ≤ 1 + (k - 1) ^ 2 * (D - 1) := by
  have hd := incidentDegree_ge_two h m hh hc hq
  have hb := localEuler_lower_bound h m M hh hm hd
  have hg : 2 ≤ cycleDimension h := by
    by_contra hn
    have hp : 0 ≤ M ^ 2 * (1 - cycleDimension h) :=
      mul_nonneg (sq_nonneg M) (by lia)
    nlinarith
  have hk₂ : 2 ≤ k₀ := by
    by_contra hn
    have h₁ : k₀ = 1 := by lia
    have := hFulton h₁
    lia
  have hlt : k₀ < k := by lia
  have hm' : M ≤ k - 1 := by lia
  have hdD := hsmall hlt
  have hD : 0 ≤ D - 1 := by lia
  have hb' := reciprocal_dimension_bound h m M D r hh hm hd hr (hslice.trans hdD)
  have hsquare : M ^ 2 ≤ (k - 1) ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hsquare hD
  exact ⟨hk₂, hlt, hm', by linarith⟩

end Quiver.RepSpace.Reduction
