/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import Mathlib.Tactic

/-! # Actual block coordinates for the two-term quiver Hom complex -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I]
variable {V : I → Type} {W : J → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]

/-- Linear maps between finite product sums are their actual source/target blocks. -/
def piLinearMapBlocks : ((∀ i, V i) →ₗ[k] (∀ j, W j)) ≃ₗ[k] (∀ i j, V i →ₗ[k] W j) where
  toFun f i j := (LinearMap.proj j).comp (f.comp (LinearMap.single k V i))
  invFun b := LinearMap.pi fun j ↦ ∑ i, (b i j).comp (LinearMap.proj i)
  left_inv f := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  right_inv b := by
    funext i j
    exact LinearMap.ext fun x ↦ LinearMap.lsum_piSingle k V k (fun i ↦ b i j) i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating a block is projection after insertion of its source summand. -/
theorem piLinearMapBlocks_apply (f : (∀ i, V i) →ₗ[k] (∀ j, W j))
    (i : I) (j : J) (x : V i) : piLinearMapBlocks f i j x = f (Pi.single i x) j := rfl

variable {Q : Type} [Quiver.{0} Q]
variable {A : I → Q → Type} {B : J → Q → Type}
variable [∀ i v, AddCommGroup (A i v)] [∀ i v, Module k (A i v)]
variable [∀ j v, AddCommGroup (B j v)] [∀ j v, Module k (B j v)]

/-- Complete block coordinates for the vertex term, before imposing commutation. -/
def vertexBlockEquiv :
    VertexMaps k Q (fun v ↦ ∀ i, A i v) (fun v ↦ ∀ j, B j v) ≃ₗ[k]
      (∀ i j, VertexMaps k Q (A i) (B j)) where
  toFun f i j v := piLinearMapBlocks (f v) i j
  invFun b v := piLinearMapBlocks.symm (fun i j ↦ b i j v)
  left_inv f := by funext v; exact piLinearMapBlocks.symm_apply_apply (f v)
  right_inv b := by
    funext i j v
    exact congrFun (congrFun (piLinearMapBlocks.apply_symm_apply
      (fun i j ↦ b i j v)) i) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complete block coordinates for the arrow term, using the same fixed sum decompositions. -/
def arrowBlockEquiv :
    ArrowMaps k Q (fun v ↦ ∀ i, A i v) (fun v ↦ ∀ j, B j v) ≃ₗ[k]
      (∀ i j, ArrowMaps k Q (A i) (B j)) where
  toFun f i j v w a := piLinearMapBlocks (f v w a) i j
  invFun b v w a := piLinearMapBlocks.symm (fun i j ↦ b i j v w a)
  left_inv f := by funext v w a; exact piLinearMapBlocks.symm_apply_apply (f v w a)
  right_inv b := by
    funext i j v w a
    exact congrFun (congrFun (piLinearMapBlocks.apply_symm_apply
      (fun i j ↦ b i j v w a)) i) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Each cochain block has the ordinary simple-pair differential at a direct sum. -/
theorem homDifferential_block (S : ∀ i, RepSpace k Q (A i))
    (T : ∀ j, RepSpace k Q (B j))
    (f : VertexMaps k Q (fun v ↦ ∀ i, A i v) (fun v ↦ ∀ j, B j v)) (i : I) (j : J) :
    arrowBlockEquiv (homDifferential (piRep S) (piRep T) f) i j =
      homDifferential (S i) (T j) (vertexBlockEquiv f i j) := by
  have hs (v w : Q) (a : v ⟶ w) (x : A i v) :
      piRep S v w a (Pi.single i x) = Pi.single i (S i v w a x) := by
    funext l
    by_cases hli : l = i
    · subst l
      simp [piRep]
    · simp [piRep, hli]
  funext v w a
  refine LinearMap.ext fun x ↦ ?_
  change T j v w a ((f v (Pi.single i x)) j) -
      (f w (piRep S v w a (Pi.single i x))) j =
    T j v w a ((f v (Pi.single i x)) j) - (f w (Pi.single i (S i v w a x))) j
  rw [hs]

end Quiver.RepSpace.Reduction
