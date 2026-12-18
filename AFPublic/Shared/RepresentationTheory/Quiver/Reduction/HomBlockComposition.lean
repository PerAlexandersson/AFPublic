/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomComplexBlocks
import Mathlib.Tactic

/-! # Composition in the actual Hom-complex block coordinates -/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k I J L : Type} [Field k] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J]
variable {V : I → Type} {W : J → Type} {U : L → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
variable [∀ l, AddCommGroup (U l)] [∀ l, Module k (U l)]

/-- Composition of arbitrary linear maps is actual matrix multiplication of their blocks. -/
theorem piLinearMapBlocks_comp (f : (∀ i, V i) →ₗ[k] (∀ j, W j))
    (g : (∀ j, W j) →ₗ[k] (∀ l, U l)) (i : I) (l : L) :
    piLinearMapBlocks (g.comp f) i l =
      ∑ j, (piLinearMapBlocks g j l).comp (piLinearMapBlocks f i j) := by
  refine LinearMap.ext fun x ↦ ?_
  symm
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, piLinearMapBlocks_apply]
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

variable {Q : Type} [Quiver.{0} Q]
variable {A B C : Q → Type}
variable [∀ v, AddCommGroup (A v)] [∀ v, Module k (A v)]
variable [∀ v, AddCommGroup (B v)] [∀ v, Module k (B v)]
variable [∀ v, AddCommGroup (C v)] [∀ v, Module k (C v)]

/-- Compose an arrow cochain after a vertex cochain. -/
def arrowAfterVertex (z : ArrowMaps k Q B C) (f : VertexMaps k Q A B) : ArrowMaps k Q A C :=
  fun v w a ↦ (z v w a).comp (f v)

/-- Compose a vertex cochain after an arrow cochain. -/
def vertexAfterArrow (g : VertexMaps k Q B C) (z : ArrowMaps k Q A B) : ArrowMaps k Q A C :=
  fun v w a ↦ (g w).comp (z v w a)

/-- Adding arrow families adds their differentials with the common vertex cochain. -/
theorem homDifferential_add_arrows (A₀ A₁ : RepSpace k Q A) (B₀ B₁ : RepSpace k Q B)
    (f : VertexMaps k Q A B) :
    homDifferential (A₀ + A₁) (B₀ + B₁) f =
      homDifferential A₀ B₀ f + homDifferential A₁ B₁ f := by
  funext v w a
  refine LinearMap.ext fun x ↦ ?_
  change (B₀ v w a (f v x) + B₁ v w a (f v x)) -
      f w (A₀ v w a x + A₁ v w a x) =
    (B₀ v w a (f v x) - f w (A₀ v w a x)) +
      (B₁ v w a (f v x) - f w (A₁ v w a x))
  rw [map_add]
  abel

variable {AA : I → Q → Type} {BB : J → Q → Type} {CC : L → Q → Type}
variable [∀ i v, AddCommGroup (AA i v)] [∀ i v, Module k (AA i v)]
variable [∀ j v, AddCommGroup (BB j v)] [∀ j v, Module k (BB j v)]
variable [∀ l v, AddCommGroup (CC l v)] [∀ l v, Module k (CC l v)]

/-- The first composition has exactly the expected intermediate-block sum. -/
theorem arrowAfterVertex_block
    (z : ArrowMaps k Q (fun v ↦ ∀ j, BB j v) (fun v ↦ ∀ l, CC l v))
    (f : VertexMaps k Q (fun v ↦ ∀ i, AA i v) (fun v ↦ ∀ j, BB j v))
    (i : I) (l : L) (v w : Q) (a : v ⟶ w) :
    arrowBlockEquiv (arrowAfterVertex z f) i l v w a =
      ∑ j, (arrowBlockEquiv z j l v w a).comp (vertexBlockEquiv f i j v) :=
  piLinearMapBlocks_comp (f v) (z v w a) i l

/-- The second composition has exactly the expected intermediate-block sum. -/
theorem vertexAfterArrow_block
    (g : VertexMaps k Q (fun v ↦ ∀ j, BB j v) (fun v ↦ ∀ l, CC l v))
    (z : ArrowMaps k Q (fun v ↦ ∀ i, AA i v) (fun v ↦ ∀ j, BB j v))
    (i : I) (l : L) (v w : Q) (a : v ⟶ w) :
    arrowBlockEquiv (vertexAfterArrow g z) i l v w a =
      ∑ j, (vertexBlockEquiv g j l w).comp (arrowBlockEquiv z i j v w a) :=
  piLinearMapBlocks_comp (z v w a) (g w) i l

end Quiver.RepSpace.Reduction
