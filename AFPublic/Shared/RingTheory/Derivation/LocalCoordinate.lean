/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import TauCeti.RingTheory.Derivation.Localization

/-! # Irreducibility of a local coordinate detected by a derivation -/

public section

namespace ParameterCurve

/-- An element vanishing at a prime whose derivative does not vanish there becomes
irreducible in the localization. -/
theorem local_coordinate {K A R : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [CommRing R] [Algebra A R] (m : Ideal A) [m.IsPrime] [IsLocalization.AtPrime R m]
    (D : Derivation K A A) (a : A) (ha : a ∈ m) (hd : D a ∉ m) :
    Irreducible (algebraMap A R a) := by
  let : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R m
  let M := IsLocalRing.maximalIdeal R
  let d := (Algebra.linearMap A R).compDer (D.restrictScalars ℤ)
  let δ : Derivation ℤ R R := d.extendOfIsLocalization m.primeCompl
  have hδ : δ (algebraMap A R a) = algebraMap A R (D a) :=
    Derivation.extendOfIsLocalization_algebraMap m.primeCompl d a
  have ha' : algebraMap A R a ∈ M := (IsLocalization.AtPrime.to_map_mem_maximal_iff R m a).mpr ha
  have hd' : δ (algebraMap A R a) ∉ M := by
    rw [hδ]
    exact fun h ↦ hd ((IsLocalization.AtPrime.to_map_mem_maximal_iff R m (D a)).mp h)
  refine ⟨(IsLocalRing.mem_maximalIdeal _).mp ha', ?_⟩
  intro b c h
  by_contra hn
  have hb : b ∈ M := (IsLocalRing.mem_maximalIdeal b).mpr fun h ↦ hn (Or.inl h)
  have hc : c ∈ M := (IsLocalRing.mem_maximalIdeal c).mpr fun h ↦ hn (Or.inr h)
  apply hd'
  rw [h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact M.add_mem (M.mul_mem_right _ hb) (M.mul_mem_right _ hc)

end ParameterCurve
