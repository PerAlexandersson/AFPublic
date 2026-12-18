/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType

import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Evaluation in the local algebra of a closed point -/

public section

namespace CechCube

/-- The localization of a finite-type subalgebra at a closed point embeds in its ambient
field, and evaluation at the point detects the nonunits of this local algebra. -/
theorem local_evaluation {k R : Type} [Field k] [IsAlgClosed k] [Field R] [Algebra k R]
    (A : Subalgebra k R) [Algebra.FiniteType k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ (B : Subalgebra k R) (ρ : B →ₐ[k] k), A ≤ B ∧
      (∀ r : B, ∃ b : A, b ∉ m ∧ (b : R) * (r : R) ∈ A) ∧
      (∀ r, ρ r ≠ 0 → IsUnit r) ∧
      (∀ a : A, a ∈ m ↔ ∀ b : B, (b : R) = (a : R) → ρ b = 0) := by
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let γ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let s : A →ₐ[k] k := γ.comp (Ideal.Quotient.mkₐ k m)
  have hs (a : A) : s a = 0 ↔ a ∈ m := by
    change γ (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
    rw [map_eq_zero_iff γ γ.injective, Ideal.Quotient.eq_zero_iff_mem]
  let P := Localization.AtPrime m
  have hjunit (b : m.primeCompl) : IsUnit (A.val (b : A)) := by
    apply isUnit_iff_ne_zero.mpr
    intro hb
    have hb' : (b : A) = 0 := Subtype.ext hb
    exact b.property (by rw [hb']; exact m.zero_mem)
  let j : P →ₐ[k] R := IsLocalization.liftAlgHom hjunit
  have hj (a : A) : j (algebraMap A P a) = (a : R) := IsLocalization.lift_eq hjunit a
  have hjinj : Function.Injective j := by
    change Function.Injective (IsLocalization.lift (S := P) hjunit)
    apply (IsLocalization.lift_injective_iff hjunit).mpr
    intro a b
    exact ⟨fun h ↦ congrArg Subtype.val (IsLocalization.injective P
      m.primeCompl_le_nonZeroDivisors h), fun h ↦ congrArg (algebraMap A P) (Subtype.ext h)⟩
  let B := j.range
  let e : P ≃ₐ[k] B := AlgEquiv.ofInjective j hjinj
  have he (z : P) : (e z : R) = j z := AlgEquiv.ofInjective_apply j hjinj z
  have hunit (b : m.primeCompl) : IsUnit (s (b : A)) :=
    isUnit_iff_ne_zero.mpr fun h ↦ b.property ((hs b).mp h)
  let η : P →ₐ[k] k := IsLocalization.liftAlgHom hunit
  have hη (a : A) : η (algebraMap A P a) = s a := IsLocalization.lift_eq hunit a
  let ρ := η.comp e.symm.toAlgHom
  have hr (z : P) : ρ (e z) = η z := by
    change η (e.symm (e z)) = η z
    rw [e.symm_apply_apply]
  have ha (a : A) : (e (algebraMap A P a) : R) = (a : R) := (he _).trans (hj a)
  have hρ (a : A) : ρ (e (algebraMap A P a)) = s a := (hr _).trans (hη a)
  refine ⟨B, ρ, ?_, ?_, ?_, ?_⟩
  · intro a ha'
    exact ⟨algebraMap A P ⟨a, ha'⟩, hj ⟨a, ha'⟩⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj m.primeCompl z
    have hh : (e z : R) * (b : R) = (a : R) := by
      have h := congrArg j hab
      rw [map_mul, hj, hj] at h
      rw [he]
      exact h
    refine ⟨b, b.property, ?_⟩
    rw [mul_comm, hh]
    exact a.property
  · intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hr] at hy
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj m.primeCompl z
    have hh : η z * s b = s a := by
      have h := congrArg η hab
      rwa [map_mul, hη, hη] at h
    have hna : a ∉ m := fun ha' ↦ (mul_ne_zero hy (hunit b).ne_zero)
      (hh.trans ((hs a).mpr ha'))
    refine IsUnit.map e.toAlgHom (isUnit_of_mul_isUnit_left (y := algebraMap A P (b : A)) ?_)
    rw [hab]
    exact IsLocalization.map_units P (⟨a, hna⟩ : m.primeCompl)
  · intro a
    constructor
    · intro hm' b hb
      have hb' : b = e (algebraMap A P a) := Subtype.ext (hb.trans (ha a).symm)
      rw [hb', hρ]
      exact (hs a).mpr hm'
    · intro h
      have h0 := h (e (algebraMap A P a)) (ha a)
      rw [hρ] at h0
      exact (hs a).mp h0

end CechCube
