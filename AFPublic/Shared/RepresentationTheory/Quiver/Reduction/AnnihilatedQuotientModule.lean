/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Algebra.Module.RingHom
import Mathlib.Tactic

/-!
# The quotient-ring action on an annihilated module

## Main declarations

* `annihilatedQuotientModule`: an actual action of R/I on a module killed by I.
* `annihilatedQuotientModule_mk_smul`: compatibility with the original action of R.

Source: companion revision 6b849680, `models-proposition-1`, hereditary perpendicular category.
This scalar descent is used on the actual module J/(IJ) when eliminating relations.
-/

@[expose] public section

namespace Quiver.RepSpace.Reduction

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The actual R/I action on an R-module annihilated by I, with the original additive group. -/
@[instance_reducible]
def annihilatedQuotientModule (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ r ∈ I, ∀ m : M, r • m = 0) : Module (R ⧸ I) M := by
  letI : SMul (R ⧸ I) M := ⟨fun q m ↦ Quotient.liftOn' q (fun r : R ↦ r • m)
    (fun a b hab ↦ sub_eq_zero.mp (by
      rw [← sub_smul]
      exact hI (a - b) ((Submodule.quotientRel_def I).mp hab) m))⟩
  exact Function.Surjective.moduleLeft (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun _ _ ↦ rfl)

/-- Quotient scalars act exactly as their representatives. -/
theorem annihilatedQuotientModule_mk_smul (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ r ∈ I, ∀ m : M, r • m = 0) (r : R) (m : M) :
    letI := annihilatedQuotientModule I hI
    Ideal.Quotient.mk I r • m = r • m := by
  rfl

end Quiver.RepSpace.Reduction
