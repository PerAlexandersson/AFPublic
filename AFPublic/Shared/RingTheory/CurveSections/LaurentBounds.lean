/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import AFPublic.Shared.RingTheory.CurveSections.FiniteRemainder
import AFPublic.Shared.RingTheory.CurveSections.LaurentSplit
import AFPublic.Shared.RingTheory.CurveSections.BoundedPoles
import AFPublic.Shared.RingTheory.CurveNormalization

/-! # Bounds for the two affine charts of a parameter curve -/

public section

namespace ParameterCurve

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Scalar patching data on two opens. The bound for the intersection is needed
for each twist, whereas surjectivity of the difference map needs only large twists. -/
structure ReciprocalBounds (U V W : Subalgebra K E) (t : E) : Prop where
  ne : t ≠ 0
  first : U ≤ W
  second : V ≤ W
  param : t ∈ U
  reciprocal : t⁻¹ ∈ V
  clear : ∀ z ∈ W, ∃ n : ℕ, t⁻¹ ^ n * z ∈ V
  split : ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ W, ∃ a ∈ U, ∃ b ∈ V, z = a + t ^ m * b
  bound : ∀ m : ℕ, ∃ L : Submodule K E, FiniteDimensional K L ∧
    ∀ z ∈ U, t⁻¹ ^ m * z ∈ V → z ∈ L

/-- The integral closure over the Laurent polynomials is obtained by inverting
the coordinate in the normalization of the affine chart. -/
private theorem laurent_clear (t : E) (ht : t ≠ 0) :
    let U := (integralClosure (Algebra.adjoin K {t}) E).restrictScalars K
    let W := (integralClosure (Algebra.adjoin K {t, t⁻¹}) E).restrictScalars K
    t ∈ U ∧ U ≤ W ∧ ∀ z ∈ W, ∃ n : ℕ, t ^ n * z ∈ U := by
  let R := Algebra.adjoin K ({t} : Set E)
  let S := Algebra.adjoin K ({t, t⁻¹} : Set E)
  have htR : t ∈ R := Algebra.subset_adjoin (Set.mem_singleton t)
  let x : R := ⟨t, htR⟩
  have hRS : R ≤ S := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  let : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  let : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hden (s : E) (hs : s ∈ S) : ∃ n : ℕ, s * t ^ n ∈ R := by
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨0, by simpa using htR⟩
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨1, by rw [pow_one, inv_mul_cancel₀ ht]; exact R.one_mem⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨i + j, ?_⟩
      rw [show (a + b) * t ^ (i + j) = a * t ^ i * t ^ j + b * t ^ j * t ^ i by
        rw [pow_add]; ring]
      exact R.add_mem (R.mul_mem hi (R.pow_mem htR j)) (R.mul_mem hj (R.pow_mem htR i))
    | mul a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact R.mul_mem hi hj⟩
  have : IsLocalization.Away x S := by
    apply IsLocalization.Away.mk
    · refine isUnit_iff_exists_inv.mpr ⟨⟨t⁻¹, Algebra.subset_adjoin (by simp)⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ ht)
    · intro s
      obtain ⟨n, hn⟩ := hden s s.property
      refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
      change ((s * algebraMap R S x ^ n : S) : E) = s.val * t ^ n
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
    · intro a b h
      have he : a = b := Subtype.ext (congrArg (fun y : S ↦ (y : E)) h)
      exact ⟨0, by rw [he]⟩
  refine ⟨isIntegral_algebraMap (A := E) (x := x), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact IsIntegral.tower_top (A := S) (show IsIntegral R z from hz)
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers x) z
        (show IsIntegral S z from hz)
    change IsIntegral R (((x ^ n : R) : E) * z) at hn
    rw [Subalgebra.coe_pow] at hn
    exact ⟨n, hn⟩

/-- The normalized affine charts have bounded intersections and eventually
span the overlap. -/
theorem laurent_bounds (hf : TauCeti.IsFunctionField K E)
    (t : E) (ht : Transcendental K t) :
    let U := (integralClosure (Algebra.adjoin K {t}) E).restrictScalars K
    let V := (integralClosure (Algebra.adjoin K {t⁻¹}) E).restrictScalars K
    let W := (integralClosure (Algebra.adjoin K {t, t⁻¹}) E).restrictScalars K
    ReciprocalBounds U V W t := by
  let U := (integralClosure (Algebra.adjoin K {t}) E).restrictScalars K
  obtain ⟨_, hfin, _⟩ := normalization hf t ht
  obtain ⟨hu, hlu, hcu⟩ := laurent_clear (K := K) t ht.ne_zero
  have hv := laurent_clear (K := K) t⁻¹ (inv_ne_zero ht.ne_zero)
  dsimp only at hv
  rw [inv_inv, Set.pair_comm] at hv
  have hr := finite_remainder t U hu (U.fg_iff_finiteType.mpr hfin) (fun _ hz ↦ hz)
  exact ⟨ht.ne_zero, hlu, hv.2.1, hu, hv.1, hv.2.2,
    laurent_split t ht.ne_zero U _ _ hlu hv.1 hcu hv.2.2 hr, bounded_poles hf t ht⟩

/-- Transport the bounds into the field carrying the specialized frames. -/
theorem ReciprocalBounds.map {T : Type} [Field T] [Algebra K T] {U V W : Subalgebra K T}
    {t : T} (h : ReciprocalBounds U V W t) (f : T →ₐ[K] E) :
    ReciprocalBounds (U.map f) (V.map f) (W.map f) (f t) := by
  refine ⟨(map_ne_zero f).mpr h.ne, Subalgebra.map_mono h.first, Subalgebra.map_mono h.second,
    ⟨_, h.param, rfl⟩, ⟨_, h.reciprocal, map_inv₀ f t⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := h.clear z hz
    exact ⟨n, _, hn, by rw [map_mul, map_pow, map_inv₀]; rfl⟩
  · obtain ⟨N, hN⟩ := h.split
    refine ⟨N, ?_⟩
    rintro m hm _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hN m hm z hz
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, by rw [map_add, map_mul, map_pow]; rfl⟩
  · intro m
    obtain ⟨L, hl, hmem⟩ := h.bound m
    refine ⟨L.map f.toLinearMap, inferInstance, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hw' : w = t⁻¹ ^ m * z := f.injective (he.trans (by
      rw [map_mul, map_pow, map_inv₀]
      rfl))
    exact ⟨z, hmem _ hz (hw' ▸ hw), rfl⟩

end ParameterCurve
