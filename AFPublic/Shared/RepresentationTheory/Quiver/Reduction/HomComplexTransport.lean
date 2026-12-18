/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteExtFamily
import Mathlib.Tactic

/-! # Transport of both actual Hom-complex terms -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W V' W' : Q → Type}
variable [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
variable [∀ v, AddCommGroup (V' v)] [∀ v, Module k (V' v)]
variable [∀ v, AddCommGroup (W' v)] [∀ v, Module k (W' v)]

/-- Coordinate transport on every vertex cochain. -/
def vertexTransportEquiv (s : ∀ v, V v ≃ₗ[k] V' v) (t : ∀ v, W v ≃ₗ[k] W' v) :
    VertexMaps k Q V W ≃ₗ[k] VertexMaps k Q V' W' where
  toFun z v := (t v).toLinearMap.comp ((z v).comp (s v).symm.toLinearMap)
  invFun z v := (t v).symm.toLinearMap.comp ((z v).comp (s v).toLinearMap)
  left_inv z := by funext v; apply LinearMap.ext; intro x; simp
  right_inv z := by funext v; apply LinearMap.ext; intro x; simp
  map_add' _ _ := by funext v; apply LinearMap.ext; intro x; simp
  map_smul' _ _ := by funext v; apply LinearMap.ext; intro x; simp

/-- Both coordinate changes commute with the actual differential, in the stated sign order. -/
theorem homDifferential_transport (s : ∀ v, V v ≃ₗ[k] V' v)
    (t : ∀ v, W v ≃ₗ[k] W' v) (A : RepSpace k Q V) (B : RepSpace k Q W)
    (H : VertexMaps k Q V W) :
    homDifferential (transport s A) (transport t B) (vertexTransportEquiv s t H) =
      arrowTransportEquiv s t (homDifferential A B H) := by
  funext v w a
  refine LinearMap.ext fun x ↦ ?_
  simp [homDifferential, vertexTransportEquiv, arrowTransportEquiv, transport,
    LinearMap.comp_apply, map_sub]

end Quiver.RepSpace.Reduction
