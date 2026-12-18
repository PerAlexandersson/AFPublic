/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Basic
import AFPublic.Shared.RingTheory.ClosedCurvePoint
import AFPublic.Shared.RingTheory.CurveFunctionField
import AFPublic.Shared.RingTheory.CurveLocalization
import AFPublic.Shared.RingTheory.DedekindTransport
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.TensorProduct.IsDomain

/-! # Base change of an affine Dedekind curve -/

public section

open scoped TensorProduct nonZeroDivisors

namespace Algebra.TensorProduct

/-- An affine curve over algebraically closed constants of characteristic zero
remains Dedekind after every field extension. A nonzero prime either lies over
a closed point or survives localization to the original function field. -/
theorem isDedekindDomain_of_curve (k U T K : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing U] [IsDedekindDomain U] [Algebra k U] [Algebra.FiniteType k U]
    [Field T] [Algebra k T] [Algebra U T] [IsScalarTower k U T] [IsFractionRing U T]
    [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T]
    [Field K] [Algebra k K] : IsDedekindDomain (U ⊗[k] K) := by
  let A := U ⊗[k] K
  have : IsNoetherianRing (K ⊗[k] U) := FiniteType.isNoetherianRing K _
  have hn : IsNoetherianRing A :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k K U).toRingEquiv
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr ⟨hn, ?_⟩
  intro P hp hP
  by_cases h : P.under U = ⊥
  · let M := Algebra.algebraMapSubmonoid A U⁰
    have hm : M ≤ P.primeCompl := by
      rintro _ ⟨u, hu, rfl⟩
      change u ∉ P.under U
      rw [h, Ideal.mem_bot]
      exact nonZeroDivisors.ne_zero hu
    have : IsDedekindDomain (T ⊗[k] K) := isDedekindDomain_of_functionField k T K
    let B := T ⊗[U] A
    let : Algebra A B := rightAlgebra
    have : IsLocalization M B := IsLocalization.tensorRight T U⁰
    have : IsDedekindDomain B := (cancelBaseChange k U T T K).symm.toRingEquiv.dedekindDomain
    exact IsLocalization.dvr_of_disjoint M B P hp hm
  · exact Ideal.dvr_of_eq_map_under U P hp h (prime_eq_map_of_nonzero_under k U K P h)

end Algebra.TensorProduct
