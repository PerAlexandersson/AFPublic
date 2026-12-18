/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.FiniteType
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Basic

/-! # A finite model of a curve with a prescribed zero -/

public section

namespace Derivation

open Polynomial

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

/-- Normalize the affine line in a finite extension of its function field.
Every nonunit polynomial remains a nonunit by integrality. -/
theorem polynomial_normalization {t : K} (ht : Transcendental k t)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set K)) K]
    (p : k[X]) (hp : ¬ IsUnit p) :
    ∃ (A : Subalgebra k K) (_ : IsDedekindDomain A) (_ : IsFractionRing A K),
      A.FG ∧ ∃ x : A, x.val = t ∧ ¬ IsUnit (aeval x p) := by
  let F := IntermediateField.adjoin k ({t} : Set K)
  let y : F := ⟨t, IntermediateField.subset_adjoin k _ (Set.mem_singleton t)⟩
  let _ : Algebra k[X] F := (aeval y).toRingHom.toAlgebra
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have he (p : k[X]) : (aeval y p).val = aeval t p := by
    exact (Polynomial.aeval_algHom_apply F.val y p).symm
  let _ : IsScalarTower k[X] F K := IsScalarTower.of_algebraMap_eq fun p ↦ (he p).symm
  let _ : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun a ↦
    ((aeval t).commutes a).symm
  let _ : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro p q hp
    apply (transcendental_iff_injective.mp ht)
    rw [← he, ← he]
    exact congrArg Subtype.val hp)
  let _ : IsFractionRing k[X] F := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨p, q, hz⟩ := (IntermediateField.mem_adjoin_simple_iff k z.val).mp z.property
    refine ⟨p, q, Subtype.ext ?_⟩
    change z.val = (aeval y p).val / (aeval y q).val
    rw [he, he, hz]
  let C := integralClosure k[X] K
  let _ : IsDedekindDomain C := integralClosure.isDedekindDomain k[X] F K
  let _ : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension k[X] F K C
  let _ : Module.Finite k[X] C := IsIntegralClosure.finite k[X] F K C
  let A := C.restrictScalars k
  refine ⟨A, ‹IsDedekindDomain C›, ‹IsFractionRing C K›, ?_, algebraMap k[X] C X, ?_, fun hn ↦ ?_⟩
  · let _ : Algebra k[X] A := (inferInstance : Algebra k[X] C)
    let _ : Module.Finite k[X] A := ‹Module.Finite k[X] C›
    let _ : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun a ↦
      Subtype.ext ((aeval (R := k) t).commutes a).symm
    exact A.fg_iff_finiteType.mpr
      (Algebra.FiniteType.trans (S := k[X]) (A := A) inferInstance inferInstance)
  · exact aeval_X t
  · let _ : FaithfulSMul k[X] C := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (fun _ _ h ↦ (transcendental_iff_injective.mp ht) (congrArg Subtype.val h))
    let _ : Algebra.IsIntegral k[X] C := IsIntegralClosure.isIntegral_algebra k[X] K
    apply hp
    apply IsUnit.of_map (algebraMap k[X] C) p
    let x : A := algebraMap k[X] C X
    have heq : aeval x p = (algebraMap k[X] C p : A) := by
      apply Subtype.ext
      change A.val (aeval x p) = aeval t p
      rw [← aeval_algHom_apply, show A.val x = t from aeval_X t]
    exact heq ▸ hn

/-- In particular, the parameter has a zero on the normalized affine line. -/
theorem curve_normalization {t : K} (ht : Transcendental k t)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set K)) K] :
    ∃ (A : Subalgebra k K) (_ : IsDedekindDomain A) (_ : IsFractionRing A K),
      A.FG ∧ ∃ x : A, x.val = t ∧ ¬ IsUnit x := by
  simpa only [aeval_X] using polynomial_normalization ht X not_isUnit_X

end Derivation
