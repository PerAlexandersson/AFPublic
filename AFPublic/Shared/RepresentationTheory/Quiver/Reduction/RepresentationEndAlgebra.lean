/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Opposite
import Mathlib.Tactic

/-! # Actual endomorphism algebras and their Hom modules -/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W X Y : Q → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]

/-- Coordinate composition, with the same order as multiplication in Module.End. -/
def homComp {A : RepSpace k Q V} {B : RepSpace k Q W} {C : RepSpace k Q X}
    (g : homSpace B C) (f : homSpace A B) : homSpace A C :=
  ⟨fun i ↦ (g.val i).comp (f.val i), by
    rw [mem_homSpace]
    intro i j c
    rw [← LinearMap.comp_assoc, (mem_homSpace _ _ _).mp g.property,
      LinearMap.comp_assoc, (mem_homSpace _ _ _).mp f.property, ← LinearMap.comp_assoc]⟩

@[simp] theorem homComp_apply {A : RepSpace k Q V} {B : RepSpace k Q W}
    {C : RepSpace k Q X} (g : homSpace B C) (f : homSpace A B) (i : Q) (x : V i) :
    (homComp g f).val i x = g.val i (f.val i x) := rfl

/-- The actual endomorphisms of a representation as a subalgebra of vertex matrices. -/
def representationEndAlgebra (A : RepSpace k Q V) : Subalgebra k (∀ i, Module.End k (V i)) where
  carrier := homSpace A A
  zero_mem' := (homSpace A A).zero_mem
  add_mem' := (homSpace A A).add_mem
  one_mem' := (mem_homSpace _ _ _).mpr (by
    intro i j c
    change (A i j c).comp LinearMap.id = LinearMap.id.comp (A i j c)
    simp)
  mul_mem' hf hg := (homComp ⟨_, hf⟩ ⟨_, hg⟩).property
  algebraMap_mem' c := by
    change algebraMap k (∀ i, Module.End k (V i)) c ∈ homSpace A A
    rw [mem_homSpace]
    intro i j a
    change (A i j a).comp (c • LinearMap.id) = (c • LinearMap.id).comp (A i j a)
    exact LinearMap.ext fun x ↦ map_smul (A i j a) c x

/-- The subalgebra and the old Hom space have exactly the same underlying linear space. -/
def representationEndHomEquiv (A : RepSpace k Q V) :
    representationEndAlgebra A ≃ₗ[k] homSpace A A where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance representationEndFinite [Finite Q] [∀ i, FiniteDimensional k (V i)]
    (A : RepSpace k Q V) : FiniteDimensional k (representationEndAlgebra A) :=
  Module.Finite.equiv (representationEndHomEquiv A).symm

/-- Precomposition makes Hom(A,B) a left module over End(A) opposite. -/
instance representationEndHomModule (A : RepSpace k Q V) (B : RepSpace k Q W) :
    Module (representationEndAlgebra A)ᵐᵒᵖ (homSpace A B) where
  smul a f := homComp f (representationEndHomEquiv A (MulOpposite.unop a))
  one_smul f := by apply Subtype.ext; funext i; exact LinearMap.comp_id _
  mul_smul a b f := by apply Subtype.ext; funext i; rfl
  smul_zero a := by apply Subtype.ext; funext i; exact LinearMap.zero_comp _
  smul_add a f g := by apply Subtype.ext; funext i; exact LinearMap.add_comp _ _ _
  add_smul a b f := by apply Subtype.ext; funext i; exact LinearMap.comp_add _ _ _
  zero_smul f := by apply Subtype.ext; funext i; exact LinearMap.comp_zero _

@[simp] theorem representationEnd_smul_apply (A : RepSpace k Q V) (B : RepSpace k Q W)
    (a : (representationEndAlgebra A)ᵐᵒᵖ) (f : homSpace A B) (i : Q) (x : V i) :
    (a • f).val i x = f.val i ((MulOpposite.unop a).val i x) := rfl

/-- The algebra's scalar action agrees with the existing base-field action. -/
theorem representationEnd_algebraMap_smul (A : RepSpace k Q V) (B : RepSpace k Q W)
    (c : k) (f : homSpace A B) :
    algebraMap k (representationEndAlgebra A)ᵐᵒᵖ c • f = c • f := by
  refine Subtype.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
  change f.val i (c • x) = c • f.val i x
  exact map_smul (f.val i) c x

/-- The Hom functor on actual morphisms, linear over the opposite endomorphism algebra. -/
def homModuleMap (T : RepSpace k Q V) {A : RepSpace k Q W} {B : RepSpace k Q X}
    (f : homSpace A B) : homSpace T A →ₗ[(representationEndAlgebra T)ᵐᵒᵖ] homSpace T B where
  toFun g := homComp f g
  map_add' g h := by apply Subtype.ext; funext i; exact LinearMap.comp_add _ _ _
  map_smul' c g := by apply Subtype.ext; funext i; rfl

@[simp] theorem homModuleMap_apply (T : RepSpace k Q V)
    {A : RepSpace k Q W} {B : RepSpace k Q X} (f : homSpace A B) (g : homSpace T A) :
    homModuleMap T f g = homComp f g := rfl

end Quiver.RepSpace.Reduction
