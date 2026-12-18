/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import AFPublic.Shared.RingTheory.DedekindComparison
import AFPublic.Shared.RingTheory.Derivation.ChartGenerators

/-! # Denominators with nonzero evaluation on a constant chart -/

public section

namespace ParameterCurve

/-- A fraction in an overring of a Dedekind chart has a denominator in the chart whose
image under the overring evaluation is nonzero. -/
theorem regular_fraction {K E F : Type} [Field K] [Field E] [Field F] [Algebra K E]
    (T : IntermediateField K E) (U : Subalgebra K E) [IsDedekindDomain U]
    [Algebra U T] [IsScalarTower U T E] [IsFractionRing U T]
    {P : Subring E} (ρ : P →+* F) (hu : U.toSubring ≤ P) (x : P) (hx : (x : E) ∈ T) :
    ∃ d : P, (d : E) ∈ U ∧ ρ d ≠ 0 ∧ (↑(d * x) : E) ∈ U := by
  obtain ⟨b, hb, hb0, hbx⟩ :=
    Derivation.LineFrame.chart_fraction_of_isFractionRing U T (x : E) hx
  let a : U := ⟨b * (x : E), hbx⟩
  let b' : U := ⟨b, hb⟩
  let ι : U →+* P := Subring.inclusion hu
  have hbP : ι b' ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  have hbx' : ι b' * x = ι a := Subtype.ext rfl
  have hclear {r q : U} (h : r * a = q * b') : ι r * x = ι q := by
    apply mul_right_cancel₀ hbP
    calc
      (ι r * x) * ι b' = ι r * (ι b' * x) := by ac_rfl
      _ = ι r * ι a := by rw [hbx']
      _ = ι q * ι b' := by simpa only [map_mul] using congrArg ι h
  obtain ⟨s, t, c, d, hst, hsa, hta⟩ := Ideal.bezout_comparison a b'
  have hcx := hclear hsa.symm
  have htx := hclear hta
  by_cases ht0 : ρ (ι t) = 0
  · have hρ : ρ (ι s) + ρ (ι t) = 1 := by
      simpa only [map_add, map_one, RingHom.comp_apply] using congrArg (ρ.comp ι) hst
    have hs0 : ρ (ι s) ≠ 0 := by
      rw [ht0, add_zero] at hρ
      exact fun h ↦ one_ne_zero (hρ.symm.trans h)
    have hc0 : ρ (ι c) ≠ 0 := by
      intro h
      apply hs0
      rw [← hcx, map_mul, h, zero_mul]
    refine ⟨ι c, c.property, hc0, ?_⟩
    rw [hcx]
    exact s.property
  · refine ⟨ι t, t.property, ht0, ?_⟩
    rw [htx]
    exact d.property

end ParameterCurve
