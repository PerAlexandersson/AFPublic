/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import AFPublic.Shared.RingTheory.Derivation.ConstantRelation

/-! # Linear disjointness of fields of constants -/

public section

namespace Derivation

/-- Coefficient derivations with common constants in the base field force linear disjointness
from any intermediate field that they annihilate. -/
theorem linearDisjoint_of_constants {B C F I : Type} [Field B] [Field C] [Field F]
    [Algebra B C] [Algebra C F] [Algebra B F] [IsScalarTower B C F]
    (d : I → Derivation ℤ C C) (δ : I → Derivation ℤ F F)
    (hd : ∀ i x, δ i (algebraMap C F x) = algebraMap C F (d i x))
    (hb : ∀ x : C, (∀ i, d i x = 0) → x ∈ (algebraMap B C).range)
    (A : IntermediateField B F) (ha : ∀ i, ∀ x ∈ A, δ i x = 0) : A.LinearDisjoint C := by
  classical
  let b := Module.Free.chooseBasis B A
  apply IntermediateField.LinearDisjoint.of_basis_left b
  by_contra hdep
  obtain ⟨s, u, hu, j, hj, hju⟩ := not_linearIndependent_iff.mp hdep
  let P (c : s → C) := ∑ i : s, algebraMap C F (c i) * A.val (b i.val) = 0
  have hu' : P (u ∘ Subtype.val) := by
    change (∑ i : s, algebraMap C F (u i.val) * A.val (b i.val)) = 0
    rw [Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ algebraMap C F (u i) * A.val (b i))]
    change (∑ i ∈ s, u i • A.val (b i)) = 0 at hu
    simpa only [Algebra.smul_def] using hu
  have hnorm (c : s → C) (hc : P c) (k : s) : P ((c k)⁻¹ • c) := by
    change (∑ i : s, algebraMap C F ((c k)⁻¹ * c i) * A.val (b i.val)) = 0
    simp only [map_mul, mul_assoc]
    rw [← Finset.mul_sum, show (∑ i : s, algebraMap C F (c i) * A.val (b i.val)) = 0 from hc,
      mul_zero]
  have hdiff : ∀ D ∈ Set.range d, ∀ c, P c → P (fun j ↦ D (c j)) := by
    rintro D ⟨i, rfl⟩ c hc
    have hz : δ i (∑ j : s, algebraMap C F (c j) * A.val (b j.val)) = 0 := by
      rw [show (∑ j : s, algebraMap C F (c j) * A.val (b j.val)) = 0 from hc, map_zero]
    have hb' (j : s) : δ i (A.val (b j.val)) = 0 := ha i _ (b j.val).property
    have hsum : ∑ j : s, A.val (b j.val) * algebraMap C F (d i (c j)) = 0 := by
      simpa only [map_sum, Derivation.leibniz, smul_eq_mul, hb', hd, mul_zero, zero_add] using hz
    change (∑ j : s, algebraMap C F (d i (c j)) * A.val (b j.val)) = 0
    simpa only [mul_comm] using hsum
  obtain ⟨c, hc, hne, hconst⟩ := exists_constant_relation (Set.range d) P hnorm hdiff
    ⟨u ∘ Subtype.val, hu', fun h ↦ hju (congrFun h ⟨j, hj⟩)⟩
  have hr (j : s) : c j ∈ (algebraMap B C).range :=
    hb _ fun i ↦ hconst _ (Set.mem_range_self i) _
  choose a hcoeff using hr
  have hmap (j : s) : algebraMap B F (a j) = algebraMap C F (c j) := by
    rw [IsScalarTower.algebraMap_apply B C F, hcoeff]
  have hsum : ∑ j : s, a j • A.val (b j.val) = 0 := by
    simpa only [Algebra.smul_def, hmap] using hc
  have hlin := b.linearIndependent.map' A.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr A.val.injective)
  have hzero := Fintype.linearIndependent_iff.mp
    (hlin.comp (fun j : s ↦ j.val) Subtype.val_injective) a hsum
  apply hne
  funext j
  change c j = 0
  rw [← hcoeff j, hzero j, map_zero]

end Derivation
