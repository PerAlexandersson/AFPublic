/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-! # Finiteness of normalization from a nonzero conductor element -/

public section

/-- If multiplication by a nonzero element carries the integral closure back
into the given Noetherian domain, the integral closure is a finite module. -/
theorem finite_integralClosure_of_conductor {R F : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field F] [Algebra R F] [IsFractionRing R F] {a : R} (ha : a ≠ 0)
    (h : ∀ z : F, IsIntegral R z → ∃ y : R, algebraMap R F y = z * algebraMap R F a) :
    Module.Finite R (integralClosure R F) := by
  let μ : integralClosure R F →ₗ[R] F :=
    (LinearMap.mulRight R (algebraMap R F a)).comp (integralClosure R F).val.toLinearMap
  let ψ := μ.codRestrict (LinearMap.range (Algebra.linearMap R F)) fun z ↦ by
    obtain ⟨y, hy⟩ := h (z : F) z.property
    exact ⟨y, hy⟩
  have ha' : algebraMap R F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha
  refine Module.Finite.of_injective ψ fun x y hxy ↦ ?_
  have he : (x : F) * algebraMap R F a = (y : F) * algebraMap R F a :=
    congrArg Subtype.val hxy
  exact Subtype.ext (mul_right_cancel₀ ha' he)
