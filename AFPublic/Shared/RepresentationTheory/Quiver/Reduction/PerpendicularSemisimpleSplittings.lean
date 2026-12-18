/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularCochainSplittings
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExtFamily
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.MultiplicityCochainCoordinates
import Mathlib.Tactic

/-! # Pairwise fixed coordinates on the semisimple Hom complex -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k I J : Type} [Field k]
variable {A B : I → J → Type}
variable [∀ i j, AddCommGroup (A i j)] [∀ i j, Module k (A i j)]
variable [∀ i j, AddCommGroup (B i j)] [∀ i j, Module k (B i j)]

/-- Distribute two arrays over a product without changing their indexing. -/
def pairPiProductEquiv : ((∀ i j, A i j) × (∀ i j, B i j)) ≃ₗ[k]
    (∀ i j, A i j × B i j) where
  toFun z i j := (z.1 i j, z.2 i j)
  invFun z := (fun i j ↦ (z i j).1, fun i j ↦ (z i j).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

attribute [local instance] Fintype.ofFinite

variable {Q : Type} [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The complementary space retains the actual simple-pair differential images. -/
abbrev semisimpleComplement (x y : P.Vertex → ℕ) :=
  ∀ (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y),
    LinearMap.range (P.simpleDifferential hT hQ p.1 q.1)

/-- Actual simple-pair Hom kernels, before identifying multiplicity maps. -/
abbrev semisimpleKernel (x y : P.Vertex → ℕ) :=
  ∀ (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y),
    LinearMap.ker (P.simpleDifferential hT hQ p.1 q.1)

open scoped Classical in
/-- Source coordinates are chosen pairwise, so no change of block height is introduced. -/
def semisimpleSourceCoordinates (x y : P.Vertex → ℕ) :
    (P.semisimpleKernel hT hQ x y × P.semisimpleComplement hT hQ x y) ≃ₗ[k]
      VertexMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
        (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) y) :=
  pairPiProductEquiv.trans
    ((LinearEquiv.piCongrRight fun p ↦ LinearEquiv.piCongrRight fun q ↦
      P.simpleSourceCoordinates hT hQ p.1 q.1).trans vertexBlockEquiv.symm)

open scoped Classical in
/-- Target coordinates use the actual new cochains and the same complementary space. -/
def semisimpleTargetCoordinates (x y : P.Vertex → ℕ) :
    (ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ×
      P.semisimpleComplement hT hQ x y) ≃ₗ[k]
      ArrowMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
        (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) y) :=
  ((FiniteExtFamily.arrowMultiplicityEquiv x y).prodCongr (LinearEquiv.refl k _)).trans
    (pairPiProductEquiv.trans
      ((LinearEquiv.piCongrRight fun p ↦ LinearEquiv.piCongrRight fun q ↦
        P.simpleTargetCoordinates hT hQ p.1 q.1).trans arrowBlockEquiv.symm))

set_option maxHeartbeats 1000000 in
-- Normalize the nested product/Pi coordinate equivalences for the actual simple preimages.
/-- In the actual pairwise coordinates the constant differential is zero plus identity. -/
theorem semisimpleDifferential_coordinates (x y : P.Vertex → ℕ)
    (f : P.semisimpleKernel hT hQ x y) (z : P.semisimpleComplement hT hQ x y) :
    homDifferential
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) x)
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) y)
        (P.semisimpleSourceCoordinates hT hQ x y (f, z)) =
      P.semisimpleTargetCoordinates hT hQ x y (0, z) := by
  classical
  apply arrowBlockEquiv.injective
  funext p q
  rw [FiniteExtFamily.base_differential_block]
  have hs : vertexBlockEquiv (P.semisimpleSourceCoordinates hT hQ x y (f, z)) p q =
      P.simpleSourceCoordinates hT hQ p.1 q.1 (f p q, z p q) :=
    congrFun (congrFun (vertexBlockEquiv.apply_symm_apply
      (fun p q ↦ P.simpleSourceCoordinates hT hQ p.1 q.1 (f p q, z p q))) p) q
  have ht : arrowBlockEquiv (P.semisimpleTargetCoordinates hT hQ x y (0, z)) p q =
      P.simpleTargetCoordinates hT hQ p.1 q.1 (0, z p q) :=
    congrFun (congrFun (arrowBlockEquiv.apply_symm_apply
      (fun p q ↦ P.simpleTargetCoordinates hT hQ p.1 q.1 (0, z p q))) p) q
  rw [hs, ht]
  exact P.simpleDifferential_coordinates hT hQ p.1 q.1 (f p q) (z p q)

set_option maxHeartbeats 1000000 in
-- Normalize the same fixed coordinate changes while retaining the prescribed Ext section.
/-- The degree-one inclusion in these coordinates is exactly the originally chosen Ext lift. -/
theorem semisimpleTargetCoordinates_left (x y : P.Vertex → ℕ)
    (η : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    P.semisimpleTargetCoordinates hT hQ x y (η, 0) =
      FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) x y η := by
  classical
  apply arrowBlockEquiv.injective
  funext p q
  rw [FiniteExtFamily.cochainLift_block]
  have ht : arrowBlockEquiv (P.semisimpleTargetCoordinates hT hQ x y (η, 0)) p q =
      P.simpleTargetCoordinates hT hQ p.1 q.1
        ((FiniteExtFamily.arrowMultiplicityEquiv x y η) p q, 0) :=
    congrFun (congrFun (arrowBlockEquiv.apply_symm_apply
      (fun p q ↦ P.simpleTargetCoordinates hT hQ p.1 q.1
        ((FiniteExtFamily.arrowMultiplicityEquiv x y η) p q, 0))) p) q
  rw [ht]
  exact zero_add _

open scoped Classical in
/-- The source splitting acts separately on each ordered pair. -/
theorem semisimpleSourceCoordinates_block (x y : P.Vertex → ℕ)
    (f : P.semisimpleKernel hT hQ x y) (z : P.semisimpleComplement hT hQ x y)
    (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) :
    vertexBlockEquiv (P.semisimpleSourceCoordinates hT hQ x y (f, z)) p q =
      (f p q).val + (P.simpleDifferential hT hQ p.1 q.1).differentialRangeSection (z p q) := by
  exact congrFun (congrFun (vertexBlockEquiv.apply_symm_apply
    (fun p q ↦ P.simpleSourceCoordinates hT hQ p.1 q.1 (f p q, z p q))) p) q

open scoped Classical in
/-- The target's inverse image coordinate is its actual coboundary component, pair by pair. -/
theorem semisimpleTargetCoordinates_symm_right (x y : P.Vertex → ℕ)
    (z : ArrowMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
      (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) y))
    (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y) :
    (((P.semisimpleTargetCoordinates hT hQ x y).symm z).2 p q).val =
      arrowBlockEquiv z p q - P.simpleExtLift hT hQ p.1 q.1
        (P.simpleExtQuotient hT hQ p.1 q.1 (arrowBlockEquiv z p q)) := rfl

open scoped Classical in
/-- Projection to the actual complementary space preserves a zero block. -/
theorem semisimpleTargetCoordinates_symm_right_zero (x y : P.Vertex → ℕ)
    (z : ArrowMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
      (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) y))
    (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y)
    (hz : arrowBlockEquiv z p q = 0) :
    ((P.semisimpleTargetCoordinates hT hQ x y).symm z).2 p q = 0 := by
  apply Subtype.ext
  rw [P.semisimpleTargetCoordinates_symm_right, hz, map_zero, map_zero, sub_self]
  rfl

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
