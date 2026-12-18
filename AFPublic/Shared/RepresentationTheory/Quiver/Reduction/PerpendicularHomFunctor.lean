/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFull
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-! # The concrete perpendicular category and its Hom functor -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open CategoryTheory

variable {k Q : Type} [Field k] [Quiver.{0} Q] {e : Q → ℕ} (E : CoordRep k Q e)

/-- Finite coordinate representations satisfying the two actual perpendicular vanishings. -/
structure PerpendicularRepresentation where
  dimension : Q → ℕ
  representation : CoordRep k Q dimension
  hom_zero : Subsingleton (homSpace E representation)
  ext_zero : Subsingleton (extSpace E representation)

instance perpendicularRepresentationCategory : Category (PerpendicularRepresentation E) where
  Hom A B := homSpace A.representation B.representation
  id A := homSpaceId A.representation
  comp f g := homComp g f
  id_comp f := by apply Subtype.ext; funext i; exact LinearMap.comp_id _
  comp_id f := by apply Subtype.ext; funext i; exact LinearMap.id_comp _
  assoc _ _ _ := rfl

instance perpendicularRepresentationPreadditive : Preadditive (PerpendicularRepresentation E) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSpace A.representation B.representation))
  add_comp _ _ _ f g h := by apply Subtype.ext; funext i; exact LinearMap.comp_add _ _ _
  comp_add _ _ _ f g h := by apply Subtype.ext; funext i; exact LinearMap.add_comp _ _ _

instance perpendicularRepresentationLinear : Linear k (PerpendicularRepresentation E) where
  homModule A B := inferInstanceAs (Module k (homSpace A.representation B.representation))
  smul_comp _ _ _ c f g := by
    refine Subtype.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    exact map_smul (g.val i) c (f.val i x)
  comp_smul _ _ _ f c g := rfl

instance perpendicularRepresentationHomFinite [Finite Q]
    (A B : PerpendicularRepresentation E) : FiniteDimensional k (A ⟶ B) :=
  inferInstanceAs (FiniteDimensional k (homSpace A.representation B.representation))

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable (T : ∀ v, UniversalProjectiveExtension E v)

/-- The actual Hom functor, with the actual opposite-algebra module action. -/
def perpendicularHomFunctor : PerpendicularRepresentation E ⥤
    ModuleCat (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ where
  obj A := ModuleCat.of _ (homSpace (fixedPerpendicularGenerator E T) A.representation)
  map f := ModuleCat.ofHom (homModuleMap (fixedPerpendicularGenerator E T) f)
  map_id A := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext (funext fun i ↦ ?_))
    exact LinearMap.id_comp _
  map_comp _ _ := rfl

/-- Faithfulness is inherited from the proved generator-vector detection theorem. -/
instance perpendicularHomFunctor_faithful : (perpendicularHomFunctor E T).Faithful where
  map_injective {A B} _f _g h :=
    homModuleMap_injective_of_perp E T A.representation B.representation A.hom_zero A.ext_zero
      (congrArg (fun h ↦ h.hom) h)

/-- Fullness is supplied by the actual corner-idempotent/arrow reconstruction. -/
theorem perpendicularHomFunctor_full
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) : (perpendicularHomFunctor E T).Full where
  map_surjective {A B} F := by
    obtain ⟨f, hf⟩ := homModuleMap_surjective_of_perp E T hT
      A.representation B.representation A.hom_zero A.ext_zero B.hom_zero B.ext_zero F.hom
    exact ⟨f, ModuleCat.hom_ext hf⟩

end Quiver.RepSpace.Reduction
