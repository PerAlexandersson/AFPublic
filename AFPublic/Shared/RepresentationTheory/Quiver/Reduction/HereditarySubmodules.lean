/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RingTheory.GlobalDimension
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-!
# Submodules and minimal epimorphisms over a hereditary ring

## Main declarations

* `projective_submodule_of_globalDimension_le_one`: submodules of projectives are projective.
* `injective_of_projective_of_superfluous_ker`: a minimal epi onto a projective is injective.

Source: companion revision 6b849680, `models-proposition-1`, the hereditary perpendicular
category paragraph. These are algebraic ingredients for eliminating admissible relations.
Superfluity is provided by TauCeti `Algebra/Module/Submodule/Superfluous.lean`, d91980bd.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

/-- Over a ring of global dimension at most one, every submodule of a projective is projective.
The ambient and quotient modules are actual modules, without a finite-generation assumption. -/
theorem projective_submodule_of_globalDimension_le_one
    (hR : TauCeti.globalDimension.{0} R ≤ 1) [Module.Projective R M]
    (S : Submodule R M) : Module.Projective R S := by
  have hz : S.mkQ.comp S.subtype = 0 := by ext x; simp
  let C := ModuleCat.shortComplexOfCompEqZero S.subtype S.mkQ hz
  have hC : C.ShortExact := ModuleCat.shortComplex_shortExact C
    (LinearMap.exact_subtype_mkQ S) S.injective_subtype S.mkQ_surjective
  have h₂ : Projective C.X₂ := inferInstanceAs (Projective (ModuleCat.of R M))
  have h₃ : HasProjectiveDimensionLE C.X₃ 1 :=
    (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE R 1).mp hR _
  have h₁ : Projective C.X₁ := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((hC.hasProjectiveDimensionLT_X₃_iff 0 h₂).mp h₃)
  exact (IsProjective.iff_projective (R := R) S).mpr h₁

/-- An epimorphism onto a projective with superfluous kernel is an isomorphism on elements.
Projectivity of its source is unnecessary: splitting and minimality suffice. -/
theorem injective_of_projective_of_superfluous_ker [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hker : TauCeti.IsSuperfluous f.ker) : Function.Injective f := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hleft : Function.LeftInverse f s := fun x ↦ by
    simpa using LinearMap.congr_fun hs x
  have hsurj : Function.Surjective s := hker.surjective_of_surjective_comp
    (by rw [hs]; exact Function.surjective_id)
  exact (hleft.rightInverse_of_surjective hsurj).injective

end Quiver.RepSpace.Reduction
