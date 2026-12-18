/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularCoordinateCokernels
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGeneratorPowers
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomExact
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFull
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful

/-!
# Every finite-dimensional end-algebra module is an actual perpendicular Hom module

## Main declarations

* `linearEquivOfExactCokernels`: the actual module isomorphism between two cokernels.
* `exists_perpendicular_hom_module`: essential surjectivity, with a constructed coordinate object.

Source: companion revision 6b849680, `models-proposition-1`, the perpendicular category
paragraph; DW Theorems 2.28 and 2.39. We choose a finite free presentation, lift its
relation matrix by the proved fullness, take the actual coordinate cokernel, and compare
its Hom module by the proved exactness. No geometric or Morita provider is assumed.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

section Cokernels

variable {R X Y N P : Type} [Ring R]
variable [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
variable [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Two surjective maps with the same presented relations give an actual linear equivalence. -/
def linearEquivOfExactCokernels (d : X →ₗ[R] Y) (p : Y →ₗ[R] N) (q : Y →ₗ[R] P)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hexp : Function.Exact d p) (hexq : Function.Exact d q) : N ≃ₗ[R] P :=
  let hk : LinearMap.ker p = LinearMap.ker q := by
    ext x
    exact (hexp x).trans (hexq x).symm
  (LinearMap.quotKerEquivOfSurjective p hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective q hq))

end Cokernels

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- Every actual finite-dimensional module is Hom from the fixed generator to an actual
finite-coordinate perpendicular object. The isomorphism respects the FULL end-algebra action. -/
theorem exists_perpendicular_hom_module
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total))
    (N : Type) [AddCommGroup N]
    [Module (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [Module k N] [IsScalarTower k
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [FiniteDimensional k N] :
    ∃ (b : Q → ℕ) (B : CoordRep k Q b),
      Subsingleton (homSpace E B) ∧ Subsingleton (extSpace E B) ∧
      Nonempty (N ≃ₗ[(representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ]
        homSpace (fixedPerpendicularGenerator E T) B) := by
  classical
  let G := fixedPerpendicularGenerator E T
  let Γ := (representationEndAlgebra G)ᵐᵒᵖ
  obtain ⟨n, m, p, d, hp, hexp⟩ := exists_generator_module_presentation E T N
  let A := generatorPowerRep E T m
  let B := generatorPowerRep E T n
  let ηm := generatorPowerHomEquiv E T m
  let ηn := generatorPowerHomEquiv E T n
  obtain ⟨hAH, hAE⟩ := generatorPowerRep_perp E T hT m
  obtain ⟨hBH, hBE⟩ := generatorPowerRep_perp E T hT n
  let D : homSpace G A →ₗ[Γ] homSpace G B :=
    ηn.toLinearMap.comp (d.comp ηm.symm.toLinearMap)
  obtain ⟨f, hf⟩ := homModuleMap_surjective_of_perp E T hT A B hAH hAE hBH hBE D
  let C := representationCokernelRep A B f
  let q := representationCokernelProjection A B f
  obtain ⟨hCH, hCE⟩ := representationCokernelRep_perp A B f E hAH hAE hBH hBE
  have hq : Function.Surjective (homModuleMap G q) :=
    homModuleMap_surjective_of_vertex_surjective E T B C hBH hBE hCH hCE q
      (representationCokernelProjection_surjective A B f)
  have he : Function.Exact (homModuleMap G f) (homModuleMap G q) :=
    homModuleMap_exact_of_vertex_exact E T A B C hAH hAE hBH hBE hCH hCE f q
      (representationCokernelProjection_exact A B f)
  let q' : (Fin n → Γ) →ₗ[Γ] homSpace G C := (homModuleMap G q).comp ηn.toLinearMap
  have he' : Function.Exact d q' := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (he (ηn x)).mp hx
      refine ⟨ηm.symm y, ηn.injective ?_⟩
      have h := LinearMap.congr_fun hf y
      change homModuleMap G f y = ηn (d (ηm.symm y)) at h
      exact h.symm.trans hy
    · rintro ⟨y, rfl⟩
      apply (he (ηn (d y))).mpr
      refine ⟨ηm y, ?_⟩
      have h := LinearMap.congr_fun hf (ηm y)
      change homModuleMap G f (ηm y) = ηn (d (ηm.symm (ηm y))) at h
      simpa only [LinearEquiv.symm_apply_apply] using h
  refine ⟨_, C, hCH, hCE, ?_⟩
  exact ⟨linearEquivOfExactCokernels d p q' hp (hq.comp ηn.surjective) hexp he'⟩

end Quiver.RepSpace.Reduction
