/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedVelocity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Differentiating a relation of marked maps

The derivative of the commutativity defect splits into the derivatives
of the representations and the vertex maps.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W
local notation "H" => VertexMaps k Q V W

/-- Differentiating an equality of defects gives a new relation modulo the
images of the two differentials. -/
theorem velocity_relation (f : homSpace A B) {p : P} {g : H}
    (h : (p, g) ∈ markedVelocity A B f.val) (r : P) (x : H)
    (he : homDifferential A B x = markedDifferential f.val r) :
    markedDifferential x p - markedDifferential g r ∈
      LinearMap.range (homDifferential A B) ⊔ LinearMap.range (markedDifferential f.val) := by
  obtain ⟨δ, d, e, hp⟩ := (mem_markedVelocity f.val p g).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  let y : H := fun i => (d i).diff (e i) (x i)
  let s : P := (arrowVelocity r.1 d, arrowVelocity r.2 e)
  apply Submodule.mem_sup.mpr
  refine ⟨homDifferential A B (-y), ⟨-y, rfl⟩, markedDifferential f.val s, ⟨s, rfl⟩, ?_⟩
  rw [map_neg]
  symm
  funext i j a
  have hh := congrArg (fun u : ArrowMaps k Q V W => (d i).diff (e j) (u i j a)) he
  change (d i).diff (e j) ((B i j a).comp (x i) - (x j).comp (A i j a)) =
    (d i).diff (e j) ((r.2 i j a).comp (f.val i) - (f.val j).comp (r.1 i j a)) at hh
  have hsub (u v : V i →ₗ[k] W j) :
      (d i).diff (e j) (u - v) = (d i).diff (e j) u - (d i).diff (e j) v := by
    ext t
    simp only [Connection.diff_apply, LinearMap.sub_apply, map_sub]
    abel
  simp only [hsub, Connection.diff_comp _ (e i), Connection.diff_comp _ (d j)] at hh
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, homDifferential_apply,
    markedDifferential, markedArrowDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    arrowVelocity, y, s]
  linear_combination (norm := abel) hh

end Quiver.RepSpace
