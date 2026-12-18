/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.NodeConductor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The conductor from a binary quadratic relation

For `local-lemma-4`, a unit discriminant permits a change of generators
that makes the quadratic relation monic in one generator.
-/

public section

namespace IsLocalRing

variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "𝔪" => maximalIdeal R

private theorem binary_node_conductor_of_isUnit (hd : ringKrullDim R ≤ 1) {a b r s t : R}
    (ha : a ∈ 𝔪) (hb : b ∈ 𝔪)
    (hgen : ∀ x ∈ 𝔪, ∃ u v : R, x = a * u + b * v)
    (hind : ∀ u v : R, a * u + b * v ∈ 𝔪 ^ 2 → u ∈ 𝔪 ∧ v ∈ 𝔪)
    (heq : r * a ^ 2 + s * a * b + t * b ^ 2 = 0)
    (hdisc : s ^ 2 - 4 * r * t ∉ 𝔪) (ht : IsUnit t)
    {z : K} (hz : IsIntegral R z) {x : R} (hx : x ∈ 𝔪) :
    ∃ y ∈ 𝔪, algebraMap R K y = z * algebraMap R K x := by
  have hne : a ≠ 0 := by
    intro ha0
    exact (notMem_maximalIdeal.mpr isUnit_one) (hind 1 0 (by simp [ha0])).1
  obtain ⟨u, rfl⟩ := ht
  let e : R := ↑u⁻¹
  have he : e * (u : R) = 1 := u.inv_mul
  have heq' : b ^ 2 = -(e * r) * a ^ 2 + -(e * s) * a * b := by
    linear_combination e * heq - b ^ 2 * he
  have hdisc' : (-(e * s)) ^ 2 + 4 * (-(e * r)) ∉ 𝔪 := by
    have hscale : (-(e * s)) ^ 2 + 4 * (-(e * r)) = e ^ 2 * (s ^ 2 - 4 * r * (u : R)) := by
      linear_combination 4 * e * r * he
    have heu : IsUnit e := (u⁻¹).isUnit
    rw [hscale, Ideal.unit_mul_mem_iff_mem _ (heu.pow 2)]
    exact hdisc
  exact node_conductor hd ha hb hne hgen hind heq' hdisc' hz hx

/-- A binary quadratic relation with unit discriminant puts the maximal
ideal in the conductor into the integral closure in the fraction field. -/
theorem binary_node_conductor (hd : ringKrullDim R ≤ 1) {a b r s t : R}
    (ha : a ∈ 𝔪) (hb : b ∈ 𝔪)
    (hgen : ∀ x ∈ 𝔪, ∃ u v : R, x = a * u + b * v)
    (hind : ∀ u v : R, a * u + b * v ∈ 𝔪 ^ 2 → u ∈ 𝔪 ∧ v ∈ 𝔪)
    (heq : r * a ^ 2 + s * a * b + t * b ^ 2 = 0)
    (hdisc : s ^ 2 - 4 * r * t ∉ 𝔪)
    {z : K} (hz : IsIntegral R z) {x : R} (hx : x ∈ 𝔪) :
    ∃ y ∈ 𝔪, algebraMap R K y = z * algebraMap R K x := by
  by_cases ht : IsUnit t
  · exact binary_node_conductor_of_isUnit hd ha hb hgen hind heq hdisc ht hz hx
  by_cases hr : IsUnit r
  · have hgen' (w : R) (hw : w ∈ 𝔪) : ∃ u v : R, w = b * u + a * v := by
      obtain ⟨u, v, huv⟩ := hgen w hw
      exact ⟨v, u, huv.trans (add_comm _ _)⟩
    have hind' (u v : R) (huv : b * u + a * v ∈ 𝔪 ^ 2) : u ∈ 𝔪 ∧ v ∈ 𝔪 :=
      (hind v u (by rwa [add_comm])).symm
    have heq' : t * b ^ 2 + s * b * a + r * a ^ 2 = 0 := by
      linear_combination heq
    have hdisc' : s ^ 2 - 4 * t * r ∉ 𝔪 := by
      simpa only [mul_right_comm (4 : R) t r] using hdisc
    exact binary_node_conductor_of_isUnit hd hb ha hgen' hind' heq' hdisc' hr hz hx
  have hrm : r ∈ 𝔪 := by
    by_contra hn
    exact hr (notMem_maximalIdeal.mp hn)
  have htm : t ∈ 𝔪 := by
    by_contra hn
    exact ht (notMem_maximalIdeal.mp hn)
  have hunit : IsUnit (r + s + t) := by
    apply notMem_maximalIdeal.mp
    intro hsum
    have hs : s ∈ 𝔪 := by
      convert (maximalIdeal R).sub_mem ((maximalIdeal R).sub_mem hsum htm) hrm using 1
      ring
    apply hdisc
    exact (maximalIdeal R).sub_mem
      (by simpa only [pow_two] using (maximalIdeal R).mul_mem_left s hs)
      ((maximalIdeal R).mul_mem_left (4 * r) htm)
  let a' := a - b
  have ha' : a' ∈ 𝔪 := (maximalIdeal R).sub_mem ha hb
  have hgen' (w : R) (hw : w ∈ 𝔪) : ∃ u v : R, w = a' * u + b * v := by
    obtain ⟨u, v, huv⟩ := hgen w hw
    exact ⟨u, u + v, huv.trans (by dsimp only [a']; ring)⟩
  have hind' (u v : R) (huv : a' * u + b * v ∈ 𝔪 ^ 2) : u ∈ 𝔪 ∧ v ∈ 𝔪 := by
    have hsum : a' * u + b * v = a * u + b * (v - u) := by
      dsimp only [a']
      ring
    rw [hsum] at huv
    obtain ⟨hu, hv⟩ := hind u (v - u) huv
    exact ⟨hu, by simpa only [sub_add_cancel] using (maximalIdeal R).add_mem hv hu⟩
  have heq' : r * a' ^ 2 + (2 * r + s) * a' * b + (r + s + t) * b ^ 2 = 0 := by
    dsimp only [a']
    linear_combination heq
  have hdisc' : (2 * r + s) ^ 2 - 4 * r * (r + s + t) ∉ 𝔪 := by
    have he : (2 * r + s) ^ 2 - 4 * r * (r + s + t) = s ^ 2 - 4 * r * t := by ring
    rwa [he]
  exact binary_node_conductor_of_isUnit hd ha' hb hgen' hind' heq' hdisc' hunit hz hx

end IsLocalRing
