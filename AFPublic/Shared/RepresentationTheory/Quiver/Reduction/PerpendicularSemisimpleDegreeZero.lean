/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSemisimpleSplittings
import Mathlib.Tactic

/-! # Actual multiplicity coordinates on the semisimple Hom kernel -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Nonzero endomorphism dimension excludes the zero old dimension vector. -/
theorem simpleObject_dimension_ne_zero (i : P.Vertex) :
    (P.simpleObject hT hQ i).dimension ≠ 0 := by
  classical
  intro hz
  have hr : Module.finrank k
      (VertexMaps k Q (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)
        (fun v ↦ Fin ((P.simpleObject hT hQ i).dimension v) → k)) = 0 := by
    rw [finrank_vertexMaps]
    simp [hz]
  have hle := Submodule.finrank_le (homSpace (P.simpleObject hT hQ i).representation
    (P.simpleObject hT hQ i).representation)
  simp only [P.simpleObject_hom_finrank hT hQ i i, ite_true, hr] at hle
  lia

/-- The whole semisimple kernel, including every off-diagonal copy pair, has the new size. -/
theorem semisimpleKernel_finrank (x y : P.Vertex → ℕ) :
    Module.finrank k (P.semisimpleKernel hT hQ x y) = ∑ i, x i * y i := by
  classical
  let _ : Fintype (FiniteExtFamily.Copy x) := Sigma.instFintype
  let _ : Fintype (FiniteExtFamily.Copy y) := Sigma.instFintype
  simp only [semisimpleKernel, Module.finrank_pi_fintype]
  change (∑ p : FiniteExtFamily.Copy x, ∑ q : FiniteExtFamily.Copy y,
    Module.finrank k (homSpace (P.simpleObject hT hQ p.1).representation
      (P.simpleObject hT hQ q.1).representation)) = _
  simp_rw [P.simpleObject_hom_finrank hT hQ]
  simp only [Fintype.sum_sigma]
  have hsum (i j : P.Vertex) :
      (∑ _ : Fin (y j), if i = j then 1 else 0) = if i = j then y j else 0 := by
    split_ifs <;> simp
  simp_rw [hsum]
  have hsum' (i : P.Vertex) : (∑ j, if i = j then y j else 0) = y i := by simp
  simp_rw [hsum']
  simp

open scoped Classical in
/-- The actual identity-simple inclusion with its proved kernel condition. -/
def semisimpleKernelInclusion (x y : P.Vertex → ℕ) :
    VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) →ₗ[k]
      P.semisimpleKernel hT hQ x y where
  toFun f p q := ⟨vertexBlockEquiv
    (FiniteExtFamily.vertexLift (P.extFamilyDimensions hT hQ) x y f) p q, by
      have h := congrArg (fun z ↦ arrowBlockEquiv z p q)
        (FiniteExtFamily.vertexLift_base_differential (P.extFamilyDimensions hT hQ)
          (P.extFamilySimples hT hQ) x y f)
      rw [FiniteExtFamily.base_differential_block] at h
      change homDifferential (P.extFamilySimples hT hQ p.1) (P.extFamilySimples hT hQ q.1)
        (vertexBlockEquiv (FiniteExtFamily.vertexLift (P.extFamilyDimensions hT hQ) x y f) p q) =
          0 at h
      exact h⟩
  map_add' _ _ := by ext p q v z b; rfl
  map_smul' _ _ := by ext p q v z b; rfl

/-- The prescribed inclusion is faithful, since every actual simple has nonzero dimension. -/
theorem semisimpleKernelInclusion_injective (x y : P.Vertex → ℕ) :
    Function.Injective (P.semisimpleKernelInclusion hT hQ x y) := by
  classical
  intro f g h
  apply FiniteExtFamily.vertexLift_injective (P.extFamilyDimensions hT hQ)
    (P.simpleObject_dimension_ne_zero hT hQ) x y
  apply vertexBlockEquiv.injective
  funext p q
  exact congrArg Subtype.val (congrFun (congrFun h p) q)

/-- Every element of the semisimple Hom kernel is the prescribed identity-simple inclusion. -/
def semisimpleKernelEquiv (x y : P.Vertex → ℕ) :
    VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ≃ₗ[k]
      P.semisimpleKernel hT hQ x y :=
  LinearEquiv.ofInjectiveOfFinrankEq (P.semisimpleKernelInclusion hT hQ x y)
    (P.semisimpleKernelInclusion_injective hT hQ x y) (by
      rw [finrank_vertexMaps, P.semisimpleKernel_finrank hT hQ x y]
      simp)

/-- Fixed source coordinates with exactly the ordinary new degree-zero space in the first factor. -/
def extSourceCoordinates (x y : P.Vertex → ℕ) :
    (VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ×
      P.semisimpleComplement hT hQ x y) ≃ₗ[k]
      VertexMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
        (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) y) :=
  ((P.semisimpleKernelEquiv hT hQ x y).prodCongr (LinearEquiv.refl k _)).trans
    (P.semisimpleSourceCoordinates hT hQ x y)

/-- The first coordinate summand is literally the original degree-zero inclusion. -/
theorem extSourceCoordinates_left (x y : P.Vertex → ℕ)
    (f : VertexMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    P.extSourceCoordinates hT hQ x y (f, 0) =
      FiniteExtFamily.vertexLift (P.extFamilyDimensions hT hQ) x y f := by
  classical
  apply vertexBlockEquiv.injective
  funext p q
  change vertexBlockEquiv (P.semisimpleSourceCoordinates hT hQ x y
    (P.semisimpleKernelEquiv hT hQ x y f, 0)) p q = _
  rw [P.semisimpleSourceCoordinates_block]
  simp only [Pi.zero_apply, map_zero, add_zero]
  rfl

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
