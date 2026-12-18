/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularModuleResolutions
public import TauCeti.RingTheory.GlobalDimension
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Tactic

/-!
# The actual perpendicular end algebra has global dimension at most one

## Main declarations

* `FiniteEndModuleResolution.hasProjectiveDimensionLE`: the actual resolution gives pd ≤ 1.
* `perpendicularEnd_globalDimension_le_one`: the full module-category global bound.

Source: companion revision 6b849680, `models-proposition-1`, hereditary perpendicular category.
The passage from finite modules to all modules uses TauCeti `RingTheory/GlobalDimension.lean`,
`globalDimension_le_tfae`, commit d91980bd (Apache-2.0), Stacks 065T. Heredity is a theorem,
not an additional provider, and no assertion about vanishing of presentation relations is made here.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory
open scoped ModuleCat.Algebra

namespace FiniteEndModuleResolution

variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N]

/-- The actual two projective modules and exact maps give pd(N) ≤ 1 among all modules. -/
theorem hasProjectiveDimensionLE (C : FiniteEndModuleResolution R N) :
    HasProjectiveDimensionLE (ModuleCat.of R N) 1 := by
  let _ := C.first_projective
  let _ := C.zeroth_projective
  have hz : C.projection.comp C.inclusion = 0 :=
    LinearMap.ext fun x ↦ C.exact.apply_apply_eq_zero x
  let S := ModuleCat.shortComplexOfCompEqZero C.inclusion C.projection hz
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S C.exact C.injective C.surjective
  have h₁ : Projective S.X₁ := inferInstanceAs (Projective (ModuleCat.of R C.first))
  have h₂ : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R C.zeroth))
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 h₂).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mp h₁)

end FiniteEndModuleResolution

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual finite end algebra is left hereditary. The criterion tests finite modules,
whose explicit length-one projective resolutions were constructed in the preceding module. -/
theorem perpendicularEnd_globalDimension_le_one
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    TauCeti.globalDimension.{0}
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ ≤ 1 := by
  let Γ := (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
  refine ((TauCeti.globalDimension_le_tfae.{0} Γ 1).out 1 2).2 ?_
  intro N hN
  let _ : Module.Finite Γ N := hN
  let _ : Module k N := ModuleCat.moduleOfAlgebraModule N
  let _ : IsScalarTower k Γ N := ModuleCat.isScalarTower_of_algebra_moduleCat N
  let _ : FiniteDimensional k N := Module.Finite.trans Γ N
  obtain ⟨C⟩ := exists_finiteEndModuleResolution E T hT hQ N
  exact C.hasProjectiveDimensionLE

end Quiver.RepSpace.Reduction
