/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedTangent

/-!
# Evaluation of the residual obstruction

The joint image of the two commuting differentials is the preimage of the residual Hom
differential. Its surjectivity is therefore equivalent to the vanishing of residual Ext.
-/

public section

namespace Quiver.RepSpace

open LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- Commutativity defects from varying the marked map and from varying the pair. -/
abbrev jointImage (f : homSpace A B) :=
  range (homDifferential A B) ⊔ range (markedDifferential f.val)

/-- A variation belongs to the joint image exactly when its residual block lies in the
image of the residual Hom differential. -/
theorem mem_jointImage_iff (f : homSpace A B) (u : ArrowMaps k Q V W) :
    u ∈ jointImage f ↔ markedObstruction f.val u ∈
      range (homDifferential (residualPair f).1 (residualPair f).2) := by
  constructor
  · intro hu
    obtain ⟨_, ⟨g, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    rw [range_markedDifferential, mem_ker] at hw
    rw [map_add, hw, add_zero, markedObstruction_homDifferential]
    exact mem_range_self _ _
  · rintro ⟨g, hg⟩
    obtain ⟨v, hv⟩ := vertexObstruction_surjective f.val g
    have hu : u - homDifferential A B v ∈ range (markedDifferential f.val) := by
      rw [range_markedDifferential, mem_ker, map_sub, markedObstruction_homDifferential, hv]
      exact sub_eq_zero.mpr hg.symm
    exact Submodule.mem_sup.mpr ⟨_, mem_range_self _ v, _, hu, by rw [add_comm, sub_add_cancel]⟩

/-- The two commuting differentials jointly cover the arrow space exactly when the
extension space from the kernel to the cokernel is zero. -/
theorem jointImage_eq_top_iff (f : homSpace A B) :
    jointImage f = ⊤ ↔ Subsingleton (extSpace (residualPair f).1 (residualPair f).2) := by
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    apply top_unique
    intro w _
    obtain ⟨u, rfl⟩ := markedObstruction_surjective f.val w
    apply (mem_jointImage_iff f u).mp
    rw [h]
    exact Submodule.mem_top
  · intro h
    apply top_unique
    intro u _
    apply (mem_jointImage_iff f u).mpr
    rw [h]
    exact Submodule.mem_top

/-- Varying the marked map against a commuting pair descends to the corresponding
commutativity defect on the kernel and cokernel. -/
theorem markedObstruction_variation (f : homSpace A B) (g : VertexMaps k Q V W)
    (p : markedPairs f.val) :
    markedObstruction f.val (markedDifferential g p.val) =
      markedDifferential (vertexObstruction f.val g) (kerCoker f.val p) := by
  let F : homSpace p.val.1 p.val.2 :=
    ⟨f.val, (mem_homSpace _ _ _).mpr ((mem_markedPairs f.val p.val).mp p.property)⟩
  have hp : markedOfHom F = p := Subtype.ext rfl
  have he := markedObstruction_homDifferential F g
  change _ = homDifferential (kerCoker f.val (markedOfHom F)).1
    (kerCoker f.val (markedOfHom F)).2 (vertexObstruction f.val g) at he
  rwa [hp] at he

end Quiver.RepSpace
