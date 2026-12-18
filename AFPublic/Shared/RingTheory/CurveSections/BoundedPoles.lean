/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import TauCeti.FieldTheory.FunctionField.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import AFPublic.Shared.RingTheory.CurveNormalization
import AFPublic.Shared.RingTheory.CurveSections.FiniteRemainder
import TauCeti.FieldTheory.FunctionField.ConstantField

/-! # A finite-dimensional space from reciprocal chart bounds -/

public section

namespace ParameterCurve

open TauCeti

variable {K T : Type} [Field K] [Field T] [Algebra K T]

/-- Every valuation ring over the constants contains one of the two coordinates,
and hence the whole normalization of that chart. -/
private theorem constant_of_both (t z : T) (hu : IsIntegral (Algebra.adjoin K {t}) z)
    (hv : IsIntegral (Algebra.adjoin K {t⁻¹}) z) : z ∈ integralClosure K T := by
  change z ∈ (integralClosure K T).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure K T).toSubring),
    Subring.mem_iInf]
  rintro ⟨P, hP⟩
  have : IsIntegrallyClosedIn P.toSubring T := inferInstanceAs (IsIntegrallyClosedIn P T)
  let B : Subalgebra K T :=
    { P.toSubring with algebraMap_mem' := fun c ↦ hP ((integralClosure K T).algebraMap_mem c) }
  have aux (x : T) (hx : x ∈ P) (h : IsIntegral (Algebra.adjoin K {x}) z) : z ∈ P := by
    have le : Algebra.adjoin K {x} ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
    have incl : (integralClosure (Algebra.adjoin K {x}) T).toSubring ≤ P.toSubring :=
      Subring.integralClosure_le_iff.mpr fun r ↦ le r.property
    exact incl h
  exact (P.mem_or_inv_mem t).elim (fun h ↦ aux _ h hu) (fun h ↦ aux _ h hv)

/-- Reduction modulo the coordinate has finite-dimensional image. Its kernel at
twist `m + 1` is the coordinate times the space at twist `m`. -/
theorem bounded_poles {K T : Type} [Field K] [Field T] [Algebra K T]
    (hf : IsFunctionField K T) (t : T) (ht : Transcendental K t) (m : ℕ) :
    let U := (integralClosure (Algebra.adjoin K {t}) T).restrictScalars K
    let V := (integralClosure (Algebra.adjoin K {t⁻¹}) T).restrictScalars K
    ∃ L : Submodule K T, FiniteDimensional K L ∧
      ∀ z ∈ U, t⁻¹ ^ m * z ∈ V → z ∈ L := by
  let U := (integralClosure (Algebra.adjoin K {t}) T).restrictScalars K
  let V := (integralClosure (Algebra.adjoin K {t⁻¹}) T).restrictScalars K
  induction m with
  | zero =>
    refine ⟨(integralClosure K T).toSubmodule, hf.finiteDimensional_algebraicClosure,
      fun z hz h ↦ ?_⟩
    rw [pow_zero, one_mul] at h
    exact constant_of_both (K := K) t z hz h
  | succ m ih =>
    obtain ⟨L, hL, hmem⟩ := ih
    obtain ⟨_, hfin, _⟩ := normalization hf t ht
    have hu : t ∈ U := isIntegral_algebraMap (x :=
      (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : Algebra.adjoin K {t}))
    obtain ⟨s, hs, _, hr⟩ :=
      finite_remainder t U hu (U.fg_iff_finiteType.mpr hfin) (fun _ hz ↦ hz)
    let W := U.toSubmodule ⊓ V.toSubmodule.comap (LinearMap.mul K T (t⁻¹ ^ (m + 1)))
    let I := U.toSubmodule.map (LinearMap.mul K T t)
    refine ⟨W, Module.Finite.iff_fg.mpr ?_, fun _ h h' ↦ ⟨h, h'⟩⟩
    apply Submodule.fg_of_fg_map_of_fg_inf_ker I.mkQ
    · have := Module.Finite.span_of_finite K hs
      apply Module.Finite.iff_fg.mp
      apply Submodule.finiteDimensional_of_le (S₂ := (Submodule.span K s).map I.mkQ)
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hr z hz.1
      have h : I.mkQ (t * a) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr ⟨a, ha, rfl⟩
      exact ⟨b, hb, by rw [map_add, h, zero_add]⟩
    · rw [Submodule.ker_mkQ]
      apply Module.Finite.iff_fg.mp
      apply Submodule.finiteDimensional_of_le (S₂ := L.map (LinearMap.mul K T t))
      rintro _ ⟨hz, a, ha, rfl⟩
      refine ⟨a, hmem a ha ?_, rfl⟩
      have h : t⁻¹ ^ (m + 1) * (t * a) ∈ V := hz.2
      rwa [pow_succ, mul_assoc, inv_mul_cancel_left₀ ht.ne_zero] at h

end ParameterCurve
