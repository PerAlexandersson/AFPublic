/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.AnnihilatedQuotientModule
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HereditarySubmodules
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.GlobalDimension

/-!
# The actual relation layer J/(IJ)

## Main declarations

* `relationLayer`: the actual quotient of J by IJ.
* `relationLayerProjection`: its R/I-linear map to R/I.
* `relationLayerProjection_injective`: heredity and radical nilpotence kill its kernel.
* `ideal_eq_mul_of_hereditary_quotient`: the resulting equality I = IJ.

Source: companion revision 6b849680, `models-proposition-1`, the hereditary perpendicular
category paragraph. This proves an algebraic relation-elimination step, without assuming a
relation-free quiver presentation or treating it as geometry.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {R : Type} [Ring R] (I J : Ideal R) [I.IsTwoSided]

/-- The actual R-module J/(IJ). -/
abbrev relationLayer := J ⧸ Submodule.comap J.subtype (I * J)

omit [I.IsTwoSided] in
/-- The ideal I annihilates this quotient, because its products with J lie in IJ. -/
theorem ideal_smul_relationLayer_zero (r : R) (hr : r ∈ I) (m : relationLayer I J) :
    r • m = 0 := by
  induction m using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (r • x) : relationLayer I J) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_mul hr x.property)

/-- The actual R/I action on J/(IJ). -/
@[instance_reducible]
def relationLayerModule : Module (R ⧸ I) (relationLayer I J) :=
  annihilatedQuotientModule I (ideal_smul_relationLayer_zero I J)

attribute [local instance] relationLayerModule

/-- The canonical map J/(IJ) → R/I, regarded first as an R-linear map. -/
def relationLayerProjectionR : relationLayer I J →ₗ[R] R ⧸ I :=
  (Submodule.comap J.subtype (I * J)).liftQ (I.mkQ.comp J.subtype)
    (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_le_left hx))

/-- The canonical map J/(IJ) → R/I, with the descended scalar action. -/
def relationLayerProjection : relationLayer I J →ₗ[R ⧸ I] R ⧸ I where
  toFun := relationLayerProjectionR I J
  map_add' := map_add _
  map_smul' q m := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (relationLayerProjectionR I J).map_smul r m

/-- On representatives, the canonical projection sends the class of x in J to its class mod I. -/
@[simp]
theorem relationLayerProjection_mk (x : J) :
    relationLayerProjection I J (Submodule.Quotient.mk x) = Ideal.Quotient.mk I x := by
  rfl

/-- All classes represented by J² lie in the radical multiple of J/(IJ). -/
theorem relationLayer_mk_mem_smul (x : R) (hx : x ∈ J ^ 2) (hxJ : x ∈ J) :
    (Submodule.Quotient.mk ⟨x, hxJ⟩ : relationLayer I J) ∈
      J.map (Ideal.Quotient.mk I) • (⊤ : Submodule (R ⧸ I) (relationLayer I J)) := by
  have h : ∀ x ∈ J * J, ∀ hxJ : x ∈ J,
      (Submodule.Quotient.mk ⟨x, hxJ⟩ : relationLayer I J) ∈
        J.map (Ideal.Quotient.mk I) • (⊤ : Submodule (R ⧸ I) (relationLayer I J)) := by
    intro z hz
    refine Submodule.mul_induction_on' (M := J) (N := J) ?_ ?_ hz
    · intro a ha b hb hab
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha)
        (show (Submodule.Quotient.mk ⟨b, hb⟩ : relationLayer I J) ∈
          (⊤ : Submodule (R ⧸ I) (relationLayer I J)) from Submodule.mem_top)
    · intro a ha b hb iha ihb hab
      exact Submodule.add_mem _ (iha (Ideal.mul_le_right ha))
        (ihb (Ideal.mul_le_right hb))
  have hsq : J ^ 2 = J * J := by
    change J ^ 1 * J = J * J
    rw [Submodule.pow_one]
  exact h x (hsq ▸ hx) hxJ

/-- Heredity makes the image of the projection projective; its kernel is superfluous because
I lies in J² and the image of J is nilpotent. Splitting therefore forces injectivity. -/
theorem relationLayerProjection_injective (hR : TauCeti.globalDimension.{0} (R ⧸ I) ≤ 1)
    (hIJ : I ≤ J ^ 2) (hJ : IsNilpotent (J.map (Ideal.Quotient.mk I))) :
    Function.Injective (relationLayerProjection I J) := by
  let f := relationLayerProjection I J
  have hproj := projective_submodule_of_globalDimension_le_one hR f.range
  let : Module.Projective (R ⧸ I) f.range := hproj
  have hker : TauCeti.IsSuperfluous f.ker := by
    refine (TauCeti.isSuperfluous_smul_top_of_isNilpotent hJ).mono ?_
    intro m hm
    obtain ⟨⟨x, hxJ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hm
    exact relationLayer_mk_mem_smul I J x (hIJ hxI) hxJ
  have hsmall : TauCeti.IsSuperfluous f.rangeRestrict.ker := by
    simpa only [LinearMap.ker_rangeRestrict] using hker
  have hinj := injective_of_projective_of_superfluous_ker f.rangeRestrict
    f.surjective_rangeRestrict hsmall
  exact fun x y hxy ↦ hinj (Subtype.ext hxy)

/-- For a hereditary quotient with nilpotent J/I, relations contained in J² satisfy I = IJ. -/
theorem ideal_eq_mul_of_hereditary_quotient
    (hR : TauCeti.globalDimension.{0} (R ⧸ I) ≤ 1) (hIJ : I ≤ J ^ 2)
    (hJ : IsNilpotent (J.map (Ideal.Quotient.mk I))) : I = I * J := by
  refine le_antisymm ?_ Ideal.mul_le_left
  intro x hx
  have hxJ : x ∈ J := Ideal.pow_le_self (by decide : 2 ≠ 0) (hIJ hx)
  have heq : (Submodule.Quotient.mk ⟨x, hxJ⟩ : relationLayer I J) = 0 := by
    apply relationLayerProjection_injective I J hR hIJ hJ
    simpa only [relationLayerProjection_mk, map_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact (Submodule.Quotient.mk_eq_zero (Submodule.comap J.subtype (I * J))).mp heq

end Quiver.RepSpace.Reduction
