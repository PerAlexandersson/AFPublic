/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Extending automorphisms in a linearly disjoint compositum -/

public section

open scoped TensorProduct

namespace IntermediateField.LinearDisjoint

/-- An automorphism of one factor of a linearly disjoint compositum extends while fixing
its other factor. -/
theorem extend_automorphism {k K F : Type} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
    {L : IntermediateField k F} (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) (σ : K ≃ₐ[k] K) :
    ∃ τ : F ≃+* F, (∀ a, τ (algebraMap K F a) = algebraMap K F (σ a)) ∧
      ∀ x ∈ L, τ x = x := by
  let P := L ⊗[k] K
  let g := IsScalarTower.toAlgHom k K F
  let μ : P →ₐ[k] F := Algebra.TensorProduct.productMap L.val g
  have hμ (l : L) (a : K) : μ (l ⊗ₜ[k] a) = (l : F) * algebraMap K F a := rfl
  have hinj : Function.Injective μ := by
    let e : P ≃ₐ[k] L ⊗[k] g.range :=
      Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) (AlgEquiv.ofInjectiveField g)
    have he : μ = (L.toSubalgebra.mulMap g.range).comp e.toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro l a
      simp only [hμ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      rfl
    rw [he]
    exact (show L.toSubalgebra.LinearDisjoint g.range from hd).injective.comp e.injective
  let : Algebra P F := μ.toRingHom.toAlgebra
  let : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let S : Subalgebra K F :=
    { μ.range.toSubring with
      algebraMap_mem' := fun a ↦ ⟨(1 : L) ⊗ₜ[k] a, by
        change μ ((1 : L) ⊗ₜ[k] a) = algebraMap K F a
        rw [hμ, L.coe_one, one_mul]⟩ }
  have hS : Algebra.adjoin K (L : Set F) ≤ S := by
    apply Algebra.adjoin_le
    intro l hl
    refine ⟨(⟨l, hl⟩ : L) ⊗ₜ[k] (1 : K), ?_⟩
    change μ ((⟨l, hl⟩ : L) ⊗ₜ[k] (1 : K)) = l
    rw [hμ]
    change l * algebraMap K F 1 = l
    rw [map_one, mul_one]
  let : IsFractionRing P F := IsFractionRing.of_field P F fun z ↦ by
    have hz : z ∈ IntermediateField.adjoin K (L : Set F) := by
      simp_all
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    obtain ⟨p, hp⟩ := hS ha
    obtain ⟨q, hq⟩ := hS hb
    refine ⟨p, q, ?_⟩
    change z = μ.toRingHom p / μ.toRingHom q
    rwa [hp, hq]
  let τ₀ : P ≃ₐ[k] P := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) σ
  let τ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv τ₀.toRingEquiv
  have hτ (l : L) (a : K) :
      τ ((l : F) * algebraMap K F a) = (l : F) * algebraMap K F (σ a) := by
    have h := IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := F) (L := F) τ₀.toRingEquiv (l ⊗ₜ[k] a)
    change τ (μ (l ⊗ₜ[k] a)) = μ (τ₀ (l ⊗ₜ[k] a)) at h
    have he : τ₀ (l ⊗ₜ[k] a) = l ⊗ₜ[k] σ a :=
      Algebra.TensorProduct.map_tmul (AlgHom.id k L) σ.toAlgHom l a
    rw [he, hμ, hμ] at h
    exact h
  refine ⟨τ, ?_, ?_⟩
  · intro a
    simpa only [L.coe_one, one_mul] using hτ 1 a
  · intro x hx
    simpa only [map_one, mul_one] using hτ (⟨x, hx⟩ : L) 1

end IntermediateField.LinearDisjoint
