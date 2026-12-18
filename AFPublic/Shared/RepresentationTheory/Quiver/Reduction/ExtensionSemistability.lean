/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Stability

/-!
# Semistability is closed under actual extensions

## Main declarations

* `Subrep.isSemistable_of_restrict_quotient`: the actual kernel/image calculation for
  every subrepresentation of an extension.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
The weak semistability predicate records subobject inequalities; total weight zero is separate.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable {V : Q → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, FiniteDimensional k (V v)]
variable {A : RepSpace k Q V} {θ : Q → ℤ}

private theorem weight_le_of_kernel_range {W' : Q → Type} [∀ v, AddCommGroup (W' v)]
    [∀ v, Module k (W' v)] {C : RepSpace k Q W'} {S : Subrep A} (g : homSpace S.restrict C)
    (hn : weight θ (fun v ↦ Module.finrank k ((Subrep.ker g).carrier v)) ≤ 0)
    (hr : weight θ (fun v ↦ Module.finrank k ((Subrep.range g).carrier v)) ≤ 0) :
    weight θ (fun v ↦ Module.finrank k (S.carrier v)) ≤ 0 := by
  have hd (v : Q) : Module.finrank k (S.carrier v) =
      Module.finrank k ((Subrep.ker g).carrier v) +
        Module.finrank k ((Subrep.range g).carrier v) := by
    have h := (g.val v).finrank_range_add_finrank_ker
    change Module.finrank k ((Subrep.range g).carrier v) +
      Module.finrank k ((Subrep.ker g).carrier v) = Module.finrank k (S.carrier v) at h
    lia
  have hw : weight θ (fun v ↦ Module.finrank k (S.carrier v)) =
      weight θ (fun v ↦ Module.finrank k ((Subrep.ker g).carrier v)) +
        weight θ (fun v ↦ Module.finrank k ((Subrep.range g).carrier v)) := by
    simp only [weight, hd, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  rw [hw]
  exact add_nonpos hn hr

/-- Every subobject of an extension is an extension of a subobject of the kernel by
a subobject of the quotient, so its weight is nonpositive. -/
theorem Subrep.isSemistable_of_restrict_quotient (K : Subrep A)
    (hK : IsSemistable θ K.restrict) (hQ : IsSemistable θ K.quotient) :
    IsSemistable θ A := by
  intro S
  let f := homComp K.projection S.inclusion
  let N := Subrep.ker f
  let R := Subrep.range f
  let g : homSpace N.restrict K.restrict := ⟨fun v ↦ {
    toFun x := ⟨x.val.val, by
      have hx := x.property
      change (K.carrier v).mkQ x.val.val = 0 at hx
      exact (Submodule.Quotient.mk_eq_zero _).mp hx⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }, by
      rw [mem_homSpace]
      intro v w a
      refine LinearMap.ext fun x ↦ ?_
      apply Subtype.ext
      rfl⟩
  have hg (v : Q) : Function.Injective (g.val v) := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : K.carrier v ↦ z.val) hxy
  have hn : weight θ (fun v ↦ Module.finrank k (N.carrier v)) ≤ 0 := by
    have h := hK (Subrep.range g)
    have hd (v : Q) : Module.finrank k ((Subrep.range g).carrier v) =
        Module.finrank k (N.carrier v) := LinearMap.finrank_range_of_inj (hg v)
    simpa only [hd] using h
  exact weight_le_of_kernel_range f hn (hQ R)

variable {W : Q → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
variable {B : RepSpace k Q W}

/-- A subobject's kernel and image suffice for extension semistability; surjectivity
onto the given semistable target is unnecessary. -/
theorem isSemistable_of_kernel_and_target (f : homSpace A B)
    (hK : IsSemistable θ (Subrep.ker f).restrict) (hB : IsSemistable θ B) :
    IsSemistable θ A := by
  intro S
  let g := homComp f S.inclusion
  let N := Subrep.ker g
  let R := Subrep.range g
  let j : homSpace N.restrict (Subrep.ker f).restrict := ⟨fun v ↦ {
    toFun x := ⟨x.val.val, x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }, by
      rw [mem_homSpace]
      intros
      refine LinearMap.ext fun x ↦ ?_
      apply Subtype.ext
      rfl⟩
  have hj (v : Q) : Function.Injective (j.val v) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (Subrep.ker f).carrier v ↦ z.val) h
  have hn : weight θ (fun v ↦ Module.finrank k (N.carrier v)) ≤ 0 := by
    have h := hK (Subrep.range j)
    have hd (v : Q) : Module.finrank k ((Subrep.range j).carrier v) =
        Module.finrank k (N.carrier v) := LinearMap.finrank_range_of_inj (hj v)
    simpa only [hd] using h
  exact weight_le_of_kernel_range g hn (hB R)

end Quiver.RepSpace.Reduction
