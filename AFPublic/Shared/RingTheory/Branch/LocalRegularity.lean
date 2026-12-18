/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Smooth.Field
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-! # Smoothness at primes of height at most one on a normal affine model -/

public section

namespace Ideal

variable {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Algebra K A] [Algebra.FiniteType K A]

/-- The localization of a normal affine domain at a prime of height at most one is a
valuation ring and is formally smooth over the ground field in characteristic zero. -/
theorem smooth_of_height_le_one (q : Ideal A) [q.IsPrime] (hq : q.height ≤ 1) :
    Algebra.FormallySmooth K (Localization.AtPrime q) ∧
      ValuationRing (Localization.AtPrime q) := by
  let R := Localization.AtPrime q
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsPrincipalIdealRing R := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one hq R
  let : Algebra.EssFiniteType A R := .of_isLocalization R q.primeCompl
  let : Algebra.EssFiniteType K R := .comp K A R
  let : Algebra.EssFiniteType K (IsLocalRing.ResidueField R) :=
    .of_surjective (IsScalarTower.toAlgHom K R (IsLocalRing.ResidueField R))
      IsLocalRing.residue_surjective
  exact ⟨TauCeti.formallySmooth_of_isRegularLocalRing, inferInstance⟩

/-- A prime of height at most one on a normal affine domain has a smooth principal
open neighborhood in characteristic zero. -/
theorem exists_smooth_away_of_height_le_one (q : Ideal A) [q.IsPrime] (hq : q.height ≤ 1) :
    ∃ a : A, a ∉ q ∧ Algebra.Smooth K (Localization.Away a) := by
  let : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.IsSmoothAt K q := (smooth_of_height_le_one (K := K) q hq).1
  exact Algebra.IsSmoothAt.exists_notMem_smooth K q

end Ideal
