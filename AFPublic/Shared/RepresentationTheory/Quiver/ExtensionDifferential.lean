/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import Mathlib.Tactic

/-! # The contravariant differential of a source extension -/

@[expose] public section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q]
  {U V W : Q → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Applying `Hom(-,W)` reverses the extension arrow. -/
def extensionDifferential (ξ : ArrowMaps k Q U V) :
    VertexMaps k Q V W →ₗ[k] ArrowMaps k Q U W where
  toFun f i j a := -(f j).comp (ξ i j a)
  map_add' := by
    intro f g
    ext i j a x
    simp [add_comm]
  map_smul' := by
    intro c f
    ext i j a x
    simp

/-- Compose at vertices with the change of extension splitting. -/
def extensionVertexPrecomp (h : VertexMaps k Q U V) :
    VertexMaps k Q V W →ₗ[k] VertexMaps k Q U W where
  toFun f i := (f i).comp (h i)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- Compose at the tail of each arrow with the change of extension splitting. -/
def extensionArrowPrecomp (h : VertexMaps k Q U V) :
    ArrowMaps k Q V W →ₗ[k] ArrowMaps k Q U W where
  toFun f i j a := (f i j a).comp (h i)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- Coboundaries become chain homotopies in the actual quiver Hom differential. -/
theorem extensionDifferential_boundary (A : RepSpace k Q U) (B : RepSpace k Q V)
    (T : RepSpace k Q W) (h : VertexMaps k Q U V) :
    extensionDifferential (W := W) (homDifferential A B h) =
      (extensionArrowPrecomp h).comp (homDifferential B T) -
        (homDifferential A T).comp (extensionVertexPrecomp h) := by
  ext f i j a x
  simp only [extensionDifferential, extensionArrowPrecomp, extensionVertexPrecomp,
    homDifferential_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, map_sub]
  abel

/-- The source extension has the expected triangular two-term Hom complex, including
the off-diagonal entry and its sign. -/
theorem homDifferential_upperBlockRep (A : RepSpace k Q U) (B : RepSpace k Q V)
    (T : RepSpace k Q W) (ξ : ArrowMaps k Q U V)
    (f : VertexMaps k Q V W) (g : VertexMaps k Q U W) (i j : Q) (a : i ⟶ j) :
    homDifferential (upperBlockRep B A ξ) T (fun i ↦ (f i).coprod (g i)) i j a =
      (homDifferential B T f i j a).coprod
        (homDifferential A T g i j a + extensionDifferential ξ f i j a) := by
  apply LinearMap.ext
  intro ⟨v, u⟩
  simp [homDifferential_apply, upperBlockRep, extensionDifferential]
  abel

end Quiver.RepSpace
