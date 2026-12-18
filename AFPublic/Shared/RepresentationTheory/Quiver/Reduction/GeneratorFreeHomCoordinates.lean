/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import Mathlib.Tactic

/-!
# Free modules realized by actual finite sums of a representation

## Main declarations

* `regularRepresentationHomEquiv`: the regular opposite endomorphism module is Hom(T,T).
* `homPiTargetModuleEquiv`: the target-sum comparison is linear over the actual end algebra.
* `homFreeSumEquiv`: Hom(T,T^I) is the actual finite free opposite-endomorphism module.
* `homTargetCoordinateEquiv`: target coordinate changes preserve that module action.

Source: companion revision 6b849680, `models-proposition-1`, the perpendicular category
paragraph; DW Theorems 2.28 and 2.39. These are explicit maps, not a Morita premise.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable (T : RepSpace k Q V)

/-- The order reversal is exactly the precomposition action on Hom(T,T). -/
def regularRepresentationHomEquiv : (representationEndAlgebra T)ᵐᵒᵖ ≃ₗ[
    (representationEndAlgebra T)ᵐᵒᵖ] homSpace T T where
  toFun a := representationEndHomEquiv T (MulOpposite.unop a)
  invFun f := MulOpposite.op ((representationEndHomEquiv T).symm f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type} {W : I → Q → Type}
variable [∀ t i, AddCommGroup (W t i)] [∀ t i, Module k (W t i)]

/-- The actual target-product decomposition, now linear over End(T) opposite. -/
def homPiTargetModuleEquiv (B : ∀ t, RepSpace k Q (W t)) :
    homSpace T (piRep B) ≃ₗ[(representationEndAlgebra T)ᵐᵒᵖ] ∀ t, homSpace T (B t) where
  toFun := homSpacePiEquiv T B
  invFun := (homSpacePiEquiv T B).symm
  left_inv := (homSpacePiEquiv T B).left_inv
  right_inv := (homSpacePiEquiv T B).right_inv
  map_add' := (homSpacePiEquiv T B).map_add
  map_smul' _ _ := rfl

/-- A power of T realizes the actual free module with that index set. -/
def homFreeSumEquiv (I : Type) :
    homSpace T (piRep (fun _ : I ↦ T)) ≃ₗ[(representationEndAlgebra T)ᵐᵒᵖ]
      (I → (representationEndAlgebra T)ᵐᵒᵖ) :=
  (homPiTargetModuleEquiv T (fun _ : I ↦ T)).trans
    (LinearEquiv.piCongrRight fun _ ↦ (regularRepresentationHomEquiv T).symm)

variable {X Y : Q → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]

/-- A change of target vertex coordinates commutes with the fixed source's end algebra. -/
def homTargetCoordinateEquiv (B : RepSpace k Q X) (s : ∀ i, X i ≃ₗ[k] Y i) :
    homSpace T B ≃ₗ[(representationEndAlgebra T)ᵐᵒᵖ] homSpace T (transport s B) where
  toFun f := ⟨fun i ↦ (s i).toLinearMap.comp (f.val i), by
    rw [mem_homSpace]
    intro i j c
    apply LinearMap.ext
    intro x
    have hf := LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c) x
    change (s j) (B i j c ((s i).symm ((s i) (f.val i x)))) =
      (s j) (f.val j (T i j c x))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg (s j) hf⟩
  invFun f := ⟨fun i ↦ (s i).symm.toLinearMap.comp (f.val i), by
    rw [mem_homSpace]
    intro i j c
    apply LinearMap.ext
    intro x
    have hf := LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c) x
    change (s j) (B i j c ((s i).symm (f.val i x))) = f.val j (T i j c x) at hf
    change B i j c ((s i).symm (f.val i x)) = (s j).symm (f.val j (T i j c x))
    simpa only [LinearEquiv.symm_apply_apply] using congrArg (s j).symm hf⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    exact (s i).symm_apply_apply (f.val i x)
  right_inv f := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    exact (s i).apply_symm_apply (f.val i x)
  map_add' f g := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    exact map_add (s i) _ _
  map_smul' _ _ := rfl

@[simp] theorem homTargetCoordinateEquiv_apply (B : RepSpace k Q X)
    (s : ∀ i, X i ≃ₗ[k] Y i) (f : homSpace T B) (i : Q) (x : V i) :
    (homTargetCoordinateEquiv T B s f).val i x = s i (f.val i x) := rfl

end Quiver.RepSpace.Reduction
