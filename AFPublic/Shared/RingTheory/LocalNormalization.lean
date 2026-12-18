/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Principal normalization of a one-dimensional local domain -/

public section

/-- The finite normalization of a Noetherian local domain of dimension at most one is a PID. -/
theorem principal_integralClosure_of_local {R F : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Module.Finite R (integralClosure R F)] (hd : ringKrullDim R ≤ 1) :
    IsPrincipalIdealRing (integralClosure R F) := by
  let C := integralClosure R F
  let : Ring.DimensionLEOne R :=
    ⟨(Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr (by simpa only [Nat.cast_one] using hd))) _⟩
  let : IsNoetherianRing C := IsNoetherianRing.of_finite R C
  let : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let : IsDedekindDomain C := { maximalOfPrime := Ring.DimensionLEOne.maximalOfPrime }
  let m := IsLocalRing.maximalIdeal R
  let J := m.map (algebraMap R C)
  apply IsPrincipalIdealRing.of_finite_maximals
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing C J).subset ?_
  intro P hP
  let : P.IsMaximal := hP
  have hP' : P.under R = m :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
  refine ⟨⟨hP.isPrime, Ideal.map_le_iff_le_comap.mpr hP'.ge⟩, ?_⟩
  intro Q hQ hQP
  let : Q.IsPrime := hQ.1
  have hQ' : m = Q.under R :=
    (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
      (show (Q.under R).IsPrime from inferInstance).ne_top
      (Ideal.map_le_iff_le_comap.mp hQ.2)
  have hQm : Q.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (R := R)
    rw [← hQ']
    exact IsLocalRing.maximalIdeal.isMaximal R
  exact (hQm.eq_of_le hP.ne_top hQP).ge
