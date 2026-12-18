/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveModules
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularFiniteModuleEquivalence
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomEssentialImage
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomExact
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Length-one finite projective resolutions over the actual perpendicular end algebra

## Main declarations

* `FiniteEndModuleResolution`: actual finite projective modules, maps and short exactness.
* `exists_finiteEndModuleResolution`: construction for every finite-dimensional module,
  using the actual perpendicular equivalence and hereditary quiver resolution.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular-category
paragraph. Both module projectivity assertions and all exactness assertions are proved.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

/-- An actual short exact projective resolution in finite modules, without minimality. -/
structure FiniteEndModuleResolution (R N : Type) [Ring R] [AddCommGroup N] [Module R N] where
  first : FGModuleCat R
  zeroth : FGModuleCat R
  first_projective : Module.Projective R first
  zeroth_projective : Module.Projective R zeroth
  inclusion : first →ₗ[R] zeroth
  projection : zeroth →ₗ[R] N
  injective : Function.Injective inclusion
  surjective : Function.Surjective projection
  exact : Function.Exact inclusion projection

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- Every finite-dimensional end-algebra module has an actual finite projective resolution
of length one. Acyclicity is used in the quiver kernel's relative projectivity. -/
theorem exists_finiteEndModuleResolution
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (N : Type) [AddCommGroup N]
    [Module (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [Module k N] [IsScalarTower k
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N]
    [FiniteDimensional k N] :
    Nonempty (FiniteEndModuleResolution
      (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ N) := by
  let G := fixedPerpendicularGenerator E T
  let Γ := (representationEndAlgebra G)ᵐᵒᵖ
  obtain ⟨b, B, hBH, hBE, ⟨η⟩⟩ := exists_perpendicular_hom_module E T hT N
  obtain ⟨R⟩ := exists_perpendicular_projective_resolution E T hT hQ B hBH hBE
  let i := homModuleMap G R.inclusion
  let p := homModuleMap G R.projection
  have hi : Function.Injective i := by
    intro f g h
    apply Subtype.ext
    funext v
    refine LinearMap.ext fun x ↦ ?_
    apply R.injective v
    exact congrArg (fun u ↦ u.val v x) h
  have hp : Function.Surjective p :=
    homModuleMap_surjective_of_vertex_surjective E T R.zeroth.representation B
      R.zeroth.hom_zero R.zeroth.ext_zero hBH hBE R.projection R.surjective
  have he : Function.Exact i p := homModuleMap_exact_of_vertex_exact E T
    R.first.representation R.zeroth.representation B
    R.first.hom_zero R.first.ext_zero R.zeroth.hom_zero R.zeroth.ext_zero hBH hBE
    R.inclusion R.projection R.exact
  refine ⟨{
    first := FGModuleCat.of Γ (homSpace G R.first.representation)
    zeroth := FGModuleCat.of Γ (homSpace G R.zeroth.representation)
    first_projective := R.first.homModule_projective T hT
    zeroth_projective := R.zeroth.homModule_projective T hT
    inclusion := i
    projection := η.symm.toLinearMap.comp p
    injective := hi
    surjective := η.symm.surjective.comp hp
    exact := ?_ }⟩
  exact η.symm.injective.comp_exact_iff_exact.mpr he

end Quiver.RepSpace.Reduction
