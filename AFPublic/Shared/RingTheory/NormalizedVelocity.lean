/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.StableConductor
public import AFPublic.Shared.RingTheory.LocalNormalization
import AFPublic.Shared.RingTheory.PrincipalNormal
import AFPublic.Shared.RingTheory.FiniteConductor
import AFPublic.Shared.RingTheory.PrimitiveFraction
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic

/-!
# Normalizing the velocity of a column

At a smooth point or an ordinary node, the normalization is a
principal ideal ring. Derivations tangent to the singular locus act
on this ring, so a primitive representative can be differentiated.
-/

public section

namespace IsLocalRing

variable {F : Type} [Field F] (R : Subring F) [IsLocalRing R] [IsNoetherianRing R]
  [IsFractionRing R F]

local notation "𝔪" => maximalIdeal R

/-- At a smooth point use the local ring itself. At a node use the
maximal ideal as the stable conductor of `local-lemma-4`. -/
theorem normalized_velocity (hd : ringKrullDim R ≤ 1) (δ : Derivation ℤ F F)
    (hδ : ∀ a : R, δ a.val ∈ R)
    (hc : (∀ z : F, IsIntegral R z → z ∈ R) ∨
      ((∀ z : F, IsIntegral R z → ∀ a ∈ 𝔪, ∃ b ∈ 𝔪, (b : F) = z * (a : F)) ∧
        ∀ a ∈ 𝔪, ∃ b ∈ 𝔪, (b : F) = δ (a : F))) :
    IsPrincipalIdealRing (integralClosure R F) ∧
      ∀ z : F, IsIntegral R z → IsIntegral R (δ z) := by
  have smooth (hs : ∀ z : F, IsIntegral R z → z ∈ R) :
      IsPrincipalIdealRing (integralClosure R F) ∧
        ∀ z : F, IsIntegral R z → IsIntegral R (δ z) := by
    have : Module.Finite R (integralClosure R F) := by
      apply finite_integralClosure_of_conductor (a := 1) one_ne_zero
      exact fun z hz ↦ ⟨⟨z, hs z hz⟩, by rw [map_one, mul_one]; rfl⟩
    refine ⟨principal_integralClosure_of_local hd, fun z hz ↦ ?_⟩
    exact isIntegral_algebraMap (x := (⟨δ z, hδ ⟨z, hs z hz⟩⟩ : R))
  rcases hc with hs | ⟨h, h'⟩
  · exact smooth hs
  by_cases hm : 𝔪 = ⊥
  · apply smooth
    intro z hz
    obtain ⟨a, ha⟩ := mem_range_of_integral_of_principal hd
      (a := 0) (by rwa [Ideal.span_singleton_zero]) hz
    exact ha ▸ a.property
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have : Module.Finite R (integralClosure R F) :=
    finite_integralClosure_of_conductor ha0 fun z hz ↦ by
      obtain ⟨b, _, hb⟩ := h z hz a ha
      exact ⟨b, hb⟩
  refine ⟨principal_integralClosure_of_local hd, fun z hz ↦ ?_⟩
  exact δ.integral_of_stable_conductor 𝔪
    ⟨a, ha, (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha0⟩ h h' hz

end IsLocalRing

/-- A nonzero vector admits a primitive scaling over the normalization. -/
theorem exists_primitive_integral {R F I : Type} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I]
    [IsPrincipalIdealRing (integralClosure R F)] (w : I → F) (hw : w ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ (∀ i, IsIntegral R (c * w i)) ∧
      ∃ r : I → F, (∀ i, IsIntegral R (r i)) ∧ ∑ i, r i * (c * w i) = 1 := by
  let S := integralClosure R F
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension F F
  obtain ⟨c, hc, h, r, hr⟩ := exists_primitive_fraction (R := S) w hw
  refine ⟨c, hc, ?_, fun i ↦ (r i : F), fun i ↦ (r i).property, hr⟩
  intro i
  obtain ⟨z, hz⟩ := h i
  rw [← hz]
  exact z.property
