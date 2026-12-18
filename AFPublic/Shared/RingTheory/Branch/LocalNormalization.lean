/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Localization.Integral

/-! # Denominators in a localized normalization -/

public section

namespace Subalgebra

/-- An element integral over the local algebra admits a denominator from the original
normalization that is a unit in the local normalization. -/
theorem local_normalization {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) (S : Subring F) [Algebra R S] [IsScalarTower R S F]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime S q] :
    let A := (integralClosure R F).restrictScalars K
    let D := (integralClosure S F).toSubring
    ∃ g : A →+* D, (∀ a, (g a : F) = a) ∧
      ∀ z : D, ∃ d : A, IsUnit (g d) ∧ (d : F) * z ∈ A := by
  intro A D
  have hAD : A.toSubring ≤ D := by
    intro x hx
    exact (show IsIntegral R x from hx).tower_top (A := S)
  let g : A →+* D := Subring.inclusion hAD
  let j : S →+* D := (algebraMap S F).codRestrict D fun _ ↦ isIntegral_algebraMap
  refine ⟨g, fun _ ↦ rfl, fun z ↦ ?_⟩
  have hz : IsIntegral S (z : F) := z.property
  obtain ⟨m, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl (z : F) hz
  let d : A := ⟨algebraMap R F (m : R), isIntegral_algebraMap⟩
  refine ⟨d, ?_, ?_⟩
  · have hg : g d = j (algebraMap R S (m : R)) := by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply R S F (m : R)
    rw [hg]
    exact (IsLocalization.map_units S m).map j
  · change IsIntegral R (algebraMap R F (m : R) * (z : F))
    simpa only [Submonoid.smul_def, Algebra.smul_def] using hm

end Subalgebra
