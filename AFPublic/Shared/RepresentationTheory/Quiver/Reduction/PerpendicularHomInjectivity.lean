/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomExact
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful

/-!
# The actual perpendicular Hom functor reflects vertexwise injections

## Main declarations

* `vertex_injective_of_homModuleMap_injective`: injectivity in the actual finite-module
  presentation forces injectivity at every old vertex, using the proved natural generator
  coordinates rather than an assumed exactness of an abstract equivalence.

Source: companion revision 6b849680, `models-proposition-1`, subobject-transport paragraph.
This is the reflection step needed to lift actual subobjects in the source-flag construction.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual generator coordinates reflect injectivity at every vertex of a perpendicular map. -/
theorem vertex_injective_of_homModuleMap_injective {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B))
    (f : homSpace A B) (hf : Function.Injective
      (homModuleMap (fixedPerpendicularGenerator E T) f)) :
    ∀ v, Function.Injective (f.val v) := by
  classical
  let HA := generatorComponents E T A hAH hAE
  let HB := generatorComponents E T B hBH hBE
  intro v x y hxy
  let p := HA.symm (Pi.single v x)
  let q := HA.symm (Pi.single v y)
  have hpq : homModuleMap (fixedPerpendicularGenerator E T) f p =
      homModuleMap (fixedPerpendicularGenerator E T) f q := by
    apply HB.injective
    funext w
    rw [generatorComponents_homModuleMap E T A B hAH hAE hBH hBE f,
      generatorComponents_homModuleMap E T A B hAH hAE hBH hBE f]
    change f.val w (HA (HA.symm (Pi.single v x)) w) =
      f.val w (HA (HA.symm (Pi.single v y)) w)
    rw [HA.apply_symm_apply, HA.apply_symm_apply]
    by_cases hw : w = v
    · subst w
      simpa only [Pi.single_eq_same] using hxy
    · simp [hw]
  have h := congrArg (fun z ↦ HA z v) (hf hpq)
  change HA (HA.symm (Pi.single v x)) v = HA (HA.symm (Pi.single v y)) v at h
  simpa only [HA.apply_symm_apply, Pi.single_eq_same] using h

end Quiver.RepSpace.Reduction
