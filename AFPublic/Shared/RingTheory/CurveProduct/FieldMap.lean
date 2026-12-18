/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import AFPublic.Shared.FieldTheory.FractionImage
import all AFPublic.Shared.RingTheory.Derivation.MovingTensor

/-! # Field maps between independent composita -/

public section

open scoped TensorProduct

namespace ParameterCurve

/-- Compatible embeddings of the factors give an embedding of their compositum
when the images of the factors remain linearly disjoint. -/
theorem compositum_map {K F E R D : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
    [Algebra K F] [Algebra K R] [Algebra K E] [Algebra K D] [Algebra F E] [Algebra R D]
    [IsScalarTower K F E] [IsScalarTower K R D]
    (T : IntermediateField K E) (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (g : T →ₐ[K] D) (hg : g.fieldRange.LinearDisjoint R) (e : F →ₐ[K] R) :
    ∃ f : E →ₐ[K] D, (∀ a, f (algebraMap F E a) = algebraMap R D (e a)) ∧
      ∀ x : T, f x = g x := by
  let P := F ⊗[K] T
  let μ : P →ₐ[K] E :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) T.val).restrictScalars K
  let m := Algebra.TensorProduct.map e (AlgHom.id K T)
  let ν₀ : (R ⊗[K] T) →ₐ[K] D :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R D) g).restrictScalars K
  let ν := ν₀.comp m
  have hμ : Function.Injective μ := product_injective T.val (by rwa [T.fieldRange_val])
  have hm : Function.Injective m :=
    TensorProduct.map_injective_of_flat_flat e.toLinearMap (AlgHom.id K T).toLinearMap
      e.injective (fun _ _ h ↦ h)
  have hν : Function.Injective ν := (product_injective g hg).comp hm
  have hμF (a : F) : μ (a ⊗ₜ[K] (1 : T)) = algebraMap F E a := by
    change algebraMap F E a * ((1 : T) : E) = _
    rw [T.coe_one, mul_one]
  have hμT (x : T) : μ ((1 : F) ⊗ₜ[K] x) = (x : E) := by
    change algebraMap F E 1 * (x : E) = _
    rw [map_one, one_mul]
  have hνF (a : F) : ν (a ⊗ₜ[K] (1 : T)) = algebraMap R D (e a) := by
    change algebraMap R D (e a) * g 1 = _
    rw [map_one, mul_one]
  have hνT (x : T) : ν ((1 : F) ⊗ₜ[K] x) = g x := by
    change algebraMap R D (e 1) * g x = _
    rw [map_one, map_one, one_mul]
  let B : Subalgebra F E :=
    { μ.range.toSubring with
      algebraMap_mem' := fun a ↦ ⟨a ⊗ₜ[K] (1 : T), hμF a⟩ }
  have hB : Algebra.adjoin F (T : Set E) ≤ B :=
    Algebra.adjoin_le fun x hx ↦ ⟨(1 : F) ⊗ₜ[K] (⟨x, hx⟩ : T), hμT ⟨x, hx⟩⟩
  have hfrac (z : E) : ∃ a b : P, μ b ≠ 0 ∧ μ b * z = μ a := by
    have hz : z ∈ IntermediateField.adjoin F (T : Set E) := by simp [ht]
    obtain ⟨c, hc, d, hdm, hzcd⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    by_cases hdz : d = 0
    · have hz0 : z = 0 := by rw [hzcd, hdz, div_zero]
      exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [hz0, mul_zero, map_zero]⟩
    · obtain ⟨a, ha⟩ := hB hc
      obtain ⟨b, hb⟩ := hB hdm
      change μ a = c at ha
      change μ b = d at hb
      refine ⟨a, b, by rwa [hb], ?_⟩
      rw [ha, hb, mul_comm]
      exact (eq_div_iff hdz).mp hzcd
  have hker (a : P) : μ a = 0 ↔ ν a = 0 :=
    (map_eq_zero_iff μ hμ).trans (map_eq_zero_iff ν hν).symm
  obtain ⟨f, hf⟩ := RingHom.exists_fraction_embedding μ.toRingHom ν.toRingHom hker hfrac
  have hfF (a : F) : f (algebraMap F E a) = algebraMap R D (e a) := by
    have h := hf (a ⊗ₜ[K] (1 : T))
    change f (μ (a ⊗ₜ[K] (1 : T))) = ν (a ⊗ₜ[K] (1 : T)) at h
    rwa [hμF, hνF] at h
  let f' : E →ₐ[K] D :=
    { toRingHom := f
      commutes' := fun a ↦ by
        change f (algebraMap K E a) = algebraMap K D a
        rw [IsScalarTower.algebraMap_apply K F E, hfF, e.commutes,
          ← IsScalarTower.algebraMap_apply K R D] }
  refine ⟨f', hfF, fun x ↦ ?_⟩
  have h := hf ((1 : F) ⊗ₜ[K] x)
  change f (μ ((1 : F) ⊗ₜ[K] x)) = ν ((1 : F) ⊗ₜ[K] x) at h
  rwa [hμT, hνT] at h

end ParameterCurve
