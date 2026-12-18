/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.Geometry.Toric.Algebraic.Cone.RationalDuality
import TauCeti.Geometry.Convex.Cone.Saturation
import Mathlib.Tactic
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

/-! # Finite integral inequalities for saturated finitely generated weight monoids

We use rational Minkowski--Weyl and integral separation from Tau Ceti `d91980bd`,
`Geometry/Toric/Algebraic/Cone/RationalDuality.lean` and
`Geometry/Convex/Cone/Saturation.lean` (Apache-2.0).
-/

public section

noncomputable section

namespace AddSubmonoid

attribute [local instance] Fintype.ofFinite

variable {Q : Type} [Finite Q]

private def realWeightMap : (Q → ℤ) →+ (Q → ℝ) where
  toFun x v := (x v : ℝ)
  map_zero' := by funext v; exact Int.cast_zero
  map_add' x y := by funext v; exact Int.cast_add _ _

private theorem realWeightMap_lattice :
    TauCeti.Toric.IsIntegralLattice (realWeightMap (Q := Q)) := by
  classical
  apply TauCeti.Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ Q) (Pi.basisFun ℝ Q)
  intro j
  funext v
  simp [realWeightMap, Pi.basisFun_apply, Pi.single_apply]

/-- Positive multiples of a finite integral weight monoid are cut out by finitely
many integral homogeneous inequalities, with no full-dimensionality premise. -/
theorem exists_finite_integral_inequalities (s : Finset (Q → ℤ)) :
    ∃ T : Finset ((Q → ℤ) →+ ℤ), ∀ x : Q → ℤ,
      x ∈ (closure (s : Set (Q → ℤ))).nsmulSaturation ↔ ∀ ell ∈ T, 0 ≤ ell x := by
  classical
  let i := realWeightMap (Q := Q)
  let S := closure (s : Set (Q → ℤ))
  let C := PointedCone.hull ℝ (i '' (s : Set (Q → ℤ)))
  have hL : TauCeti.Toric.IsIntegralLattice i := realWeightMap_lattice
  have hC : TauCeti.Toric.IsLatticeRational i C :=
    TauCeti.Toric.isLatticeRational_hull_image i s
  obtain ⟨T, hT⟩ := hL.isLatticeRational_iff_exists_dual_image.mp hC
  have hS : S.FG := isAddFG_iff.mpr ⟨s, rfl⟩
  have hsaturate (x : Q → ℤ) : x ∈ S.nsmulSaturation ↔ i x ∈ C := by
    constructor
    · intro hx
      have h := i.nsmulSaturation_le_latticePoints_hull_image (K := ℝ) S hx
      simpa only [S, AddMonoidHom.hull_image_coe_addSubmonoid_closure,
        PointedCone.mem_latticePoints] using h
    · intro hx
      apply hS.mem_nsmulSaturation_iff_forall_nonneg.mpr
      intro ell hell
      have hle : C ≤ PointedCone.dual
          (LinearMap.id : Module.Dual ℝ (Q → ℝ) →ₗ[ℝ] Module.Dual ℝ (Q → ℝ))
          {hL.realCharacter ell} := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v, hv, rfl⟩
        have hv' := hell v (subset_closure hv)
        refine PointedCone.mem_dual.mpr ?_
        intro φ hφ
        rw [Set.mem_singleton_iff] at hφ
        subst φ
        change (0 : ℝ) ≤ hL.realCharacter ell (i v)
        rw [hL.realCharacter_apply]
        exact_mod_cast hv'
      have he := hle hx
      simp only [PointedCone.mem_dual, Set.mem_singleton_iff, forall_eq,
        LinearMap.id_apply, hL.realCharacter_apply] at he
      exact_mod_cast he
  refine ⟨T, fun x ↦ ?_⟩
  rw [hsaturate, hT]
  simp only [PointedCone.mem_dual, Set.forall_mem_image, Finset.mem_coe,
    LinearMap.id_apply, hL.realCharacter_apply]
  constructor
  · intro h ell hell
    exact_mod_cast h hell
  · intro h ell hell
    exact_mod_cast h ell hell

end AddSubmonoid
