/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Product charts inside a common field and tensor contractions -/

public section

namespace CechCube

open scoped TensorProduct
open PiTensorProduct

variable {n : ℕ} {I k F R : Type*} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra k R] (e : Fin n → F →ₐ[k] R)

/-- Products of elements in the specified charts in the different factors. -/
@[expose] def pureProducts (B : Fin n → Subalgebra k F) : Submonoid R where
  carrier := {r | ∃ u : Fin n → F, (∀ i, u i ∈ B i) ∧ r = ∏ i, e i (u i)}
  one_mem' := ⟨fun _ ↦ 1, fun i ↦ (B i).one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨fun i ↦ u i * v i, fun i ↦ (B i).mul_mem (hu i) (hv i),
      by simp [Finset.prod_mul_distrib]⟩

/-- Coordinate ring of a product chart in the common ambient field. -/
@[expose] def productChart (B : Fin n → Subalgebra k F) : Subring R :=
  (Algebra.adjoin k (pureProducts e B : Set R)).toSubring

theorem productChart_mono {B C : Fin n → Subalgebra k F} (h : B ≤ C) :
    productChart e B ≤ productChart e C := by
  change Algebra.adjoin k (pureProducts e B : Set R) ≤ Algebra.adjoin k (pureProducts e C : Set R)
  exact Algebra.adjoin_mono fun _ ⟨u, hu, h'⟩ ↦ ⟨u, fun i ↦ h i (hu i), h'⟩

theorem mem_productChart {B : Fin n → Subalgebra k F} (i : Fin n) {a : F}
    (ha : a ∈ B i) : e i a ∈ productChart e B := by
  apply Algebra.subset_adjoin (s := (pureProducts e B : Set R))
  refine ⟨fun j ↦ if j = i then a else 1, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with h
    exacts [h ▸ ha, (B j).one_mem]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem productChart_le_ker {B : Fin n → Subalgebra k F} (P : R →ₗ[k] k)
    (hp : ∀ u : Fin n → F, (∀ i, u i ∈ B i) → P (∏ i, e i (u i)) = 0)
    {r : R} (hr : r ∈ productChart e B) : P r = 0 := by
  have he : (Algebra.adjoin k (pureProducts e B : Set R)).toSubmodule ≤
      LinearMap.ker P := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hp u hu
  exact he hr

/-- The tensor multiplication associated to the chosen independent copies. -/
@[expose] noncomputable def tensorMap : (⨂[k] _ : Fin n, F) →ₗ[k] R :=
  lift ((MultilinearMap.mkPiAlgebra k (Fin n) R).compLinearMap fun i ↦ (e i).toLinearMap)

/-- Contract along each tensor factor and extend to the common field
using a single linear retraction, independent of the contraction. -/
theorem exists_contractions [Fintype I] (he : Function.Injective (tensorMap e))
    (ℓ : Fin n → I → F →ₗ[k] k) (hz : ∀ i, ∑ a, ℓ i a = 0) :
    ∃ P : (Fin n → I) → R →ₗ[k] k, (∀ i x, ∑ a, P (Function.update x i a) = 0) ∧
      ∀ x (u : Fin n → F), P x (∏ i, e i (u i)) = ∏ i, ℓ i (x i) (u i) := by
  obtain ⟨s, hs⟩ := (tensorMap e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr he)
  let p (x : Fin n → I) : (⨂[k] _ : Fin n, F) →ₗ[k] k :=
    lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i ↦ ℓ i (x i))
  have hp (x : Fin n → I) (u : Fin n → F) : p x (tprod k u) = ∏ i, ℓ i (x i) (u i) := by
    unfold p
    rw [lift.tprod]
    rfl
  refine ⟨fun x ↦ (p x).comp s, ?_, ?_⟩
  · intro i x
    have hz' : ∑ a, p (Function.update x i a) = 0 := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ ?_)
      change (∑ a, p (Function.update x i a)) (tprod k u) = (0 : k)
      simp only [LinearMap.sum_apply, hp]
      have hsum : ∑ a, ℓ i a (u i) = 0 := by rw [← LinearMap.sum_apply, hz, LinearMap.zero_apply]
      simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      have hr (a : I) : (∏ j ∈ Finset.univ.erase i, ℓ j (Function.update x i a j) (u j)) =
          ∏ j ∈ Finset.univ.erase i, ℓ j (x j) (u j) := by
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      simp_rw [hr, ← Finset.sum_mul, hsum, zero_mul]
    ext r
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← LinearMap.sum_apply, hz', LinearMap.zero_apply]
  · intro x u
    have ht : tensorMap e (tprod k u) = ∏ i, e i (u i) := by
      rw [tensorMap, lift.tprod]
      rfl
    have hsu : s (tensorMap e (tprod k u)) = tprod k u := LinearMap.congr_fun hs _
    rw [LinearMap.comp_apply, ← ht, hsu, hp]

end CechCube
