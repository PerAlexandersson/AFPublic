/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomEssentialImage
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFull
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The actual perpendicular category is equivalent to finite end-algebra modules

## Main declarations

* `representationEndHomScalarTower`: compatibility with the original field action.
* `perpendicularFiniteHomFunctor`: the actual Hom functor into finitely generated modules.
* `perpendicularFiniteHomFunctor_essSurj`: every finite module has a constructed preimage.
* `perpendicularFiniteModuleEquivalence`: full faithfulness and essential surjectivity assembled.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-category paragraph;
DW Theorems 2.28 and 2.39. No categorical equivalence is assumed as a provider.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory
open scoped ModuleCat.Algebra

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W : Q → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

instance representationEndHomScalarTower (T : RepSpace k Q V) (B : RepSpace k Q W) :
    IsScalarTower k (representationEndAlgebra T)ᵐᵒᵖ (homSpace T B) where
  smul_assoc c a f := by
    apply Subtype.ext
    funext i
    refine LinearMap.ext fun x ↦ ?_
    change f.val i (c • ((MulOpposite.unop a).val i x)) =
      c • f.val i ((MulOpposite.unop a).val i x)
    exact map_smul (f.val i) c _

instance representationEndHomFinite [Finite Q]
    [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
    (T : RepSpace k Q V) (B : RepSpace k Q W) :
    Module.Finite (representationEndAlgebra T)ᵐᵒᵖ (homSpace T B) :=
  Module.Finite.of_restrictScalars_finite k (representationEndAlgebra T)ᵐᵒᵖ (homSpace T B)

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual Hom functor, with finitely generated modules as its precise codomain. -/
def perpendicularFiniteHomFunctor : PerpendicularRepresentation E ⥤
    FGModuleCat (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ where
  obj A := FGModuleCat.of _ (homSpace (fixedPerpendicularGenerator E T) A.representation)
  map f := FGModuleCat.ofHom (homModuleMap (fixedPerpendicularGenerator E T) f)
  map_id A := by
    apply FGModuleCat.hom_ext
    exact congrArg (fun f ↦ f.hom) ((perpendicularHomFunctor E T).map_id A)
  map_comp _ _ := rfl

instance perpendicularFiniteHomFunctor_faithful : (perpendicularFiniteHomFunctor E T).Faithful where
  map_injective {A B} _f _g h :=
    homModuleMap_injective_of_perp E T A.representation B.representation A.hom_zero A.ext_zero
      (congrArg (fun h ↦ h.hom.hom) h)

/-- Fullness is exactly the already proved commuting-corner reconstruction. -/
theorem perpendicularFiniteHomFunctor_full
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) : (perpendicularFiniteHomFunctor E T).Full where
  map_surjective {A B} F := by
    obtain ⟨f, hf⟩ := homModuleMap_surjective_of_perp E T hT
      A.representation B.representation A.hom_zero A.ext_zero B.hom_zero B.ext_zero F.hom.hom
    exact ⟨f, FGModuleCat.hom_ext hf⟩

/-- Every finite module is finite-dimensional over k and is the actual Hom module constructed
from a finite presentation. This is essential surjectivity, not just density on objects. -/
theorem perpendicularFiniteHomFunctor_essSurj
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) : (perpendicularFiniteHomFunctor E T).EssSurj where
  mem_essImage N := by
    let Γ := (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
    let _ : Module k N := ModuleCat.moduleOfAlgebraModule N.obj
    let _ : IsScalarTower k Γ N := ModuleCat.isScalarTower_of_algebra_moduleCat N.obj
    let _ : FiniteDimensional k N := Module.Finite.trans Γ N
    obtain ⟨b, B, hH, hExt, ⟨η⟩⟩ := exists_perpendicular_hom_module E T hT N
    exact ⟨⟨b, B, hH, hExt⟩, ⟨η.symm.toFGModuleCatIso⟩⟩

/-- The actual category equivalence, assembled from the proved Hom functor. -/
def perpendicularFiniteModuleEquivalence
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) :
    PerpendicularRepresentation E ≌
      FGModuleCat (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ := by
  let _ := perpendicularFiniteHomFunctor_full E T hT
  let _ := perpendicularFiniteHomFunctor_essSurj E T hT
  let _ : (perpendicularFiniteHomFunctor E T).IsEquivalence := {}
  exact (perpendicularFiniteHomFunctor E T).asEquivalence

end Quiver.RepSpace.Reduction
