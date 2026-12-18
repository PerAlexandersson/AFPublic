/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import AFPublic.Shared.LinearAlgebra.CechCubeTensor

import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RingTheory.TensorProduct.IsDomain

/-! # A common field for independent tensor factors -/

public section

namespace CechCube

open scoped TensorProduct
open PiTensorProduct

private theorem isDomain_tensorPower (k F I : Type) [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] [Finite I] : IsDomain (⨂[k] _ : I, F) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    let _ := ih
    exact (reindexAlgEquiv (R := k) (fun _ ↦ F) e.symm).toMulEquiv.isDomain
  | h_empty =>
    exact (isEmptyAlgEquiv (R := k) PEmpty (fun _ ↦ F)).toMulEquiv.isDomain
  | h_option ih =>
    let _ := ih
    exact (optionAlgEquiv (R := k) (fun _ ↦ F)).toMulEquiv.isDomain

/-- The common field of the independent tensor factors is the fraction field of any
subalgebra containing the images of subalgebras that generate their respective factors
as fraction fields. -/
theorem product_fraction_field (k F : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (n : ℕ) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (e : Fin n → F →ₐ[k] R),
      Function.Injective (tensorMap e) ∧
      ∀ (A : Fin n → Subalgebra k F) [∀ i, IsFractionRing (A i) F] (B : Subalgebra k R),
        (∀ i, ∀ a ∈ A i, e i a ∈ B) → IsFractionRing B R := by
  let P := PiTensorProduct k (fun _ : Fin n ↦ F)
  let : IsDomain P := isDomain_tensorPower k F (Fin n)
  let R := FractionRing P
  let f : P →ₐ[k] R := IsScalarTower.toAlgHom k P R
  let e (i : Fin n) : F →ₐ[k] R := f.comp (singleAlgHom (R := k) (A := fun _ ↦ F) i)
  have he : tensorMap e = f.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
    change tensorMap e (tprod k x) = f (tprod k x)
    rw [tensorMap, lift.tprod]
    change (∏ i, f (singleAlgHom (R := k) (A := fun _ ↦ F) i (x i))) = f (tprod k x)
    rw [tprod_eq_prod_singleAlgHom, map_prod]
  refine ⟨R, inferInstance, inferInstance, e, ?_, ?_⟩
  · rw [he]
    exact IsFractionRing.injective P R
  · intro A hA B hB
    let C := IntermediateField.adjoin k (B : Set R)
    have hBC : (B : Set R) ⊆ C := IntermediateField.subset_adjoin _ _
    have hfactor (i : Fin n) (x : F) : e i x ∈ C := by
      let _ := hA i
      obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A i) x
      change (a : F) / (b : F) = x at hab
      rw [← hab, map_div₀]
      exact C.div_mem (hBC (hB i a a.property)) (hBC (hB i b b.property))
    have himage (p : P) : f p ∈ C := by
      refine PiTensorProduct.induction_on p (fun r x ↦ ?_) (fun p q hp hq ↦ ?_)
      · rw [Algebra.smul_def, map_mul, f.commutes, tprod_eq_prod_singleAlgHom, map_prod]
        exact C.mul_mem (C.algebraMap_mem r) (C.prod_mem fun i _ ↦ hfactor i (x i))
      · rw [map_add]
        exact C.add_mem hp hq
    refine IsFractionRing.of_field B R fun z ↦ ?_
    have hz : z ∈ C := by
      obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective P z
      rw [← hpq]
      exact C.div_mem (himage p) (himage q)
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    rw [Algebra.adjoin_eq] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

/-- Over algebraically closed constants, finitely many copies of a field embed in a common
field so that their tensor multiplication is injective. -/
theorem product_field (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (n : ℕ) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (e : Fin n → F →ₐ[k] R),
      Function.Injective (tensorMap e) := by
  obtain ⟨R, hR, hAlg, e, he, _⟩ := product_fraction_field k F n
  exact ⟨R, hR, hAlg, e, he⟩

end CechCube
