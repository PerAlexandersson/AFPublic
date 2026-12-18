/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import TauCeti.RingTheory.UniversallyJapanese

/-! # A nonzero conductor element for a finite-type domain -/

public section

namespace Subalgebra

/-- A finite-type domain over a field has a common denominator for its normalization
in its fraction field. -/
theorem affine_conductor {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) [Algebra.FiniteType K R] [IsFractionRing R F] :
    ∃ d : F, d ≠ 0 ∧ ∀ z : F, IsIntegral R z → d * z ∈ R := by
  let : TauCeti.Ring.IsJapanese R := TauCeti.Ring.IsUniversallyJapanese.isJapanese K R
  let N := integralClosure R F
  let : Module.Finite R N := TauCeti.Ring.IsN1.finite_integralClosure F
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := N)
  let f := N.val.toLinearMap
  have hspan : Submodule.span R (f '' (s : Set N)) = N.toSubmodule := by
    rw [← Submodule.map_span, hs, Submodule.map_top]
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rintro ⟨a, rfl⟩
    exact a.property
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s f
  have hclear (z : F) (hz : z ∈ Submodule.span R (f '' (s : Set N))) : (d : R) • z ∈ R := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      obtain ⟨b, hb⟩ := hd a ha
      rw [← hb]
      exact b.property
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact R.add_mem hx hy
    | smul a x _ hx =>
      rw [smul_comm (d : R) a x, Algebra.smul_def a]
      exact R.mul_mem a.property hx
  refine ⟨algebraMap R F d, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero d)
  · intro z hz
    have hmem : z ∈ Submodule.span R (f '' (s : Set N)) := by
      rw [hspan]
      exact hz
    rw [← Algebra.smul_def]
    exact hclear z hmem

end Subalgebra
