/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Local rings of an affine curve after extending the constants -/

public section

open scoped nonZeroDivisors
open IsLocalization

variable {A : Type} [CommRing A] [IsDomain A]

/-- At primes surviving a localization with Dedekind target, the original
local rings at nonzero primes are discrete valuation rings. -/
theorem IsLocalization.dvr_of_disjoint (M : Submonoid A) (B : Type) [CommRing B]
    [Algebra A B] [IsLocalization M B] [IsDedekindDomain B]
    (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥) (h : M ≤ P.primeCompl) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let C := Localization.AtPrime P
  let : Algebra B C := localizationAlgebraOfSubmonoidLe B C M P.primeCompl h
  have : IsScalarTower A B C := localization_isScalarTower_of_submonoid_le B C M P.primeCompl h
  have : IsLocalization (P.primeCompl.map (algebraMap A B)) C :=
    isLocalization_of_submonoid_le B C M P.primeCompl h
  have hn : P.primeCompl.map (algebraMap A B) ≤ B⁰ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _
      (IsLocalization.injective B (h.trans P.primeCompl_le_nonZeroDivisors))]
    exact nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors hx)
  have : IsNoetherianRing C := IsLocalization.isNoetherianRing
    (P.primeCompl.map (algebraMap A B)) C inferInstance
  have hnf := IsLocalization.AtPrime.not_isField A hp C
  exact ((IsDiscreteValuationRing.TFAE C hnf).out 1 3).mpr
    (IsLocalization.isDedekindDomain B hn C)

/-- At a prime extended from a closed point of a Dedekind base, a local
parameter downstairs generates the maximal ideal upstairs. -/
theorem Ideal.dvr_of_eq_map_under (B : Type) [CommRing B] [IsDedekindDomain B]
    [Algebra B A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥)
    (hq : P.under B ≠ ⊥) (he : P = (P.under B).map (algebraMap B A)) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let q := P.under B
  let C := Localization.AtPrime P
  let := Localization.AtPrime.algebraOfLiesOver q P
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq _
  apply ((IsDiscreteValuationRing.TFAE C (IsLocalization.AtPrime.not_isField A hp C)).out 5 1).mp
  rw [← Localization.AtPrime.map_eq_maximalIdeal,
    congrArg (Ideal.map (algebraMap A C)) he]
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq B (Localization.AtPrime q) C, ← Ideal.map_map]
  infer_instance
