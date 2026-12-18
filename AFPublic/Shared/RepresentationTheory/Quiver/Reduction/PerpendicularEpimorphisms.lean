/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularCoordinateCokernels
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomEssentialImage

/-!
# Epimorphisms in the actual perpendicular category

## Main declarations

* `perpendicular_epi_iff_vertex_surjective`: categorical epis are exactly vertexwise surjections.
* `vertex_surjective_of_homModuleMap_surjective`: the fixed generator reflects surjectivity.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular-category
paragraph. The first result uses the actual coordinate cokernel, not an assumed abelian
embedding. The second uses actual representing generator vectors.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- The categorical epimorphisms are exactly the actual vertexwise surjections. -/
theorem perpendicular_epi_iff_vertex_surjective {A B : PerpendicularRepresentation E}
    (f : A ⟶ B) : Epi f ↔ ∀ i, Function.Surjective (f.val i) := by
  constructor
  · intro hf
    let _ := hf
    obtain ⟨hCH, hCE⟩ := representationCokernelRep_perp A.representation B.representation f E
      A.hom_zero A.ext_zero B.hom_zero B.ext_zero
    let C : PerpendicularRepresentation E :=
      ⟨_, representationCokernelRep A.representation B.representation f, hCH, hCE⟩
    let q : B ⟶ C := representationCokernelProjection A.representation B.representation f
    have he : f ≫ q = 0 := by
      refine Subtype.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      have hex := representationCokernelProjection_exact A.representation B.representation f i
      exact hex.apply_apply_eq_zero x
    have hq : q = 0 := (cancel_epi f).mp (by simpa using he)
    intro i y
    apply (representationCokernelProjection_exact A.representation B.representation f i y).mp
    change q.val i y = 0
    rw [hq]
    rfl
  · intro hf
    constructor
    intro Z g h he
    refine Subtype.ext (funext fun i ↦ LinearMap.ext fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := hf i y
    exact congrArg (fun u ↦ u.val i x) he

variable (T : ∀ v, UniversalProjectiveExtension E v)

/-- Surjectivity of the actual Hom-module map forces surjectivity at every old vertex. -/
theorem vertex_surjective_of_homModuleMap_surjective {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B))
    (f : homSpace A B)
    (hf : Function.Surjective (homModuleMap (fixedPerpendicularGenerator E T) f)) :
    ∀ i, Function.Surjective (f.val i) := by
  classical
  intro i y
  let HA := generatorComponents E T A hAH hAE
  let HB := generatorComponents E T B hBH hBE
  obtain ⟨x, hx⟩ := hf (HB.symm (Pi.single i y))
  refine ⟨HA x i, ?_⟩
  have he := congrArg (fun h ↦ HB h i) hx
  change f.val i (HA x i) = HB (HB.symm (Pi.single i y)) i at he
  simpa only [LinearEquiv.apply_symm_apply, Pi.single_eq_same] using he

end Quiver.RepSpace.Reduction
