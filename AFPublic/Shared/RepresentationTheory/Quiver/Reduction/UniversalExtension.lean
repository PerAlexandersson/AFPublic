/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import Mathlib.Tactic

/-! # The Hom and Ext calculation for a universal extension -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t t'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {A : RepSpace k Q V} (K : Subrep A) (B : RepSpace k Q W)

/-- The Hom map of the universal extension is bijective when its quotient is perpendicular. -/
theorem homRestrict_bijective_of_perp
    [Subsingleton (homSpace K.quotient B)] [Subsingleton (extSpace K.quotient B)] :
    Function.Bijective (homRestrict K B) := by
  obtain ⟨_, h12, h23, _, _, _⟩ := contravariant_six_term_exact K B
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h12).mpr (Subsingleton.elim _ _),
    (LinearMap.surjective_iff_eq_zero_of_exact h23).mpr (Subsingleton.elim _ _)⟩

/-- Restriction along the source inclusion is the Hom equivalence in the projection step. -/
def homRestrictEquivOfPerp
    [Subsingleton (homSpace K.quotient B)] [Subsingleton (extSpace K.quotient B)] :
    homSpace A B ≃ₗ[k] homSpace K.restrict B :=
  LinearEquiv.ofBijective (homRestrict K B) (homRestrict_bijective_of_perp K B)

/-- The Ext map of the universal extension is bijective when its quotient is perpendicular. -/
theorem extRestrict_bijective_of_perp [Subsingleton (extSpace K.quotient B)] :
    Function.Bijective (extRestrict K B) := by
  obtain ⟨_, _, _, _, h45, hsurj⟩ := contravariant_six_term_exact K B
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h45).mpr (Subsingleton.elim _ _), hsurj⟩

/-- Restriction along the source inclusion is the Ext equivalence in the projection step. -/
def extRestrictEquivOfPerp [Subsingleton (extSpace K.quotient B)] :
    extSpace A B ≃ₗ[k] extSpace K.restrict B :=
  LinearEquiv.ofBijective (extRestrict K B) (extRestrict_bijective_of_perp K B)

/-- The universal connecting isomorphism puts the extended source in the perpendicular category.
For `0 → U → U' → E^m → 0`, the first hypothesis is `Hom(E,U)=0`, the second is
`Ext(E,E^m)=0`, and the third is the defining universal-extension connecting isomorphism. -/
theorem universalExtension_perp_of_connecting_bijective
    [Subsingleton (homSpace B K.restrict)] [Subsingleton (extSpace B K.quotient)]
    (hδ : Function.Bijective (covariantConnecting B K)) :
    Subsingleton (homSpace B A) ∧ Subsingleton (extSpace B A) := by
  obtain ⟨_, h12, h23, h34, h45, _⟩ := covariant_six_term_exact B K
  have hH (f : homSpace B A) : f = 0 := by
    have hz : homQuotient B K f = 0 := by
      apply hδ.injective
      simpa only [map_zero] using h23.apply_apply_eq_zero f
    obtain ⟨z, he⟩ := (h12 f).mp hz
    have hz0 : z = 0 := Subsingleton.elim _ _
    simpa only [hz0, map_zero] using he.symm
  have hE (f : extSpace B A) : f = 0 := by
    obtain ⟨z, he⟩ := (h45 f).mp (Subsingleton.elim _ _)
    obtain ⟨x, hx⟩ := hδ.surjective z
    rw [← hx] at he
    exact he.symm.trans (h34.apply_apply_eq_zero x)
  exact ⟨⟨fun f g ↦ (hH f).trans (hH g).symm⟩, ⟨fun f g ↦ (hE f).trans (hE g).symm⟩⟩

end Quiver.RepSpace.Reduction
