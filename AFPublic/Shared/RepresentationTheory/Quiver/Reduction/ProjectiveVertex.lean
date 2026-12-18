/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic
public import Mathlib.Logic.Equiv.PartialEquiv

/-! # Vertex projectives in the coordinate representation model -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {W : Q → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The projective at `v` has one basis vector for every path from `v`. -/
def vertexProjective (v : Q) : RepSpace k Q (fun i ↦ Path v i →₀ k) :=
  fun _ _ e ↦ Finsupp.lmapDomain k k (fun p ↦ p.cons e)

/-- Transport along a path in a representation. -/
def pathAction (B : RepSpace k Q W) {v : Q} : {i : Q} → Path v i → (W v →ₗ[k] W i)
  | _, .nil => LinearMap.id
  | _, .cons p e => (B _ _ e).comp (pathAction B p)

/-- The morphism from the projective determined by a vector at its starting vertex. -/
def vertexProjectiveHom (v : Q) (B : RepSpace k Q W) (x : W v) :
    homSpace (vertexProjective (k := k) v) B := by
  refine ⟨fun i ↦ Finsupp.linearCombination k (fun p : Path v i ↦ pathAction B p x), ?_⟩
  rw [mem_homSpace]
  intro i j e
  refine Finsupp.lhom_ext fun p c ↦ ?_
  simp [vertexProjective, pathAction]

/-- Evaluation at the trivial path gives the projective's representing property. -/
def vertexProjectiveHomEquiv (v : Q) (B : RepSpace k Q W) :
    homSpace (vertexProjective (k := k) v) B ≃ₗ[k] W v where
  toFun f := f.val v (Finsupp.single Path.nil 1)
  invFun x := vertexProjectiveHom v B x
  left_inv f := by
    refine Subtype.ext (funext fun i ↦ Finsupp.lhom_ext fun p c ↦ ?_)
    have hp : ∀ {i : Q} (p : Path v i),
        pathAction B p (f.val v (Finsupp.single Path.nil 1)) = f.val i (Finsupp.single p 1) := by
      intro i p
      induction p with
      | nil => rfl
      | @cons i j p e ih =>
        have hf := congrArg (fun h ↦ h (Finsupp.single p 1))
          ((mem_homSpace _ _ _).mp f.property i j e)
        simpa [vertexProjective, pathAction, ih] using hf
    change Finsupp.linearCombination k _ (Finsupp.single p c) = _
    rw [Finsupp.linearCombination_single, hp,
      show Finsupp.single p c = c • Finsupp.single p (1 : k) by simp, map_smul]
  right_inv x := by simp [vertexProjectiveHom, pathAction]
  map_add' f g := by simp
  map_smul' c f := by simp

/-- A primitive for an arbitrary arrow cochain on the path-basis projective. -/
def projectivePrimitive (v : Q) (B : RepSpace k Q W)
    (d : ArrowMaps k Q (fun i ↦ Path v i →₀ k) W) :
    {i : Q} → Path v i → W i
  | _, .nil => 0
  | _, .cons p e => B _ _ e (projectivePrimitive v B d p) - d _ _ e (Finsupp.single p 1)

/-- The Hom differential out of the vertex projective is surjective. -/
theorem vertexProjective_homDifferential_surjective (v : Q) (B : RepSpace k Q W) :
    Function.Surjective (homDifferential (vertexProjective (k := k) v) B) := by
  intro d
  let f : VertexMaps k Q (fun i ↦ Path v i →₀ k) W :=
    fun i ↦ Finsupp.linearCombination k (fun p : Path v i ↦ projectivePrimitive v B d p)
  refine ⟨f, ?_⟩
  funext i j e
  refine Finsupp.lhom_ext fun p c ↦ ?_
  change (B i j e) (f i (Finsupp.single p c)) -
    f j (vertexProjective v i j e (Finsupp.single p c)) = d i j e (Finsupp.single p c)
  simp only [f, vertexProjective, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, map_smul, projectivePrimitive, smul_sub]
  have he : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
  rw [he, map_smul]
  abel

/-- First Ext from a vertex projective vanishes, by the explicit surjective differential. -/
theorem vertexProjective_ext_subsingleton (v : Q) (B : RepSpace k Q W) :
    Subsingleton (extSpace (vertexProjective (k := k) v) B) := by
  rw [extSpace, LinearMap.range_eq_top.mpr (vertexProjective_homDifferential_surjective v B)]
  infer_instance

/-- A zero target vertex is perpendicular to its projective, in both Hom and first Ext. -/
theorem vertexProjective_perp_of_zero (v : Q) (B : RepSpace k Q W) [Subsingleton (W v)] :
    Subsingleton (homSpace (vertexProjective (k := k) v) B) ∧
      Subsingleton (extSpace (vertexProjective (k := k) v) B) := by
  exact ⟨(vertexProjectiveHomEquiv v B).injective.subsingleton,
    vertexProjective_ext_subsingleton v B⟩

/-- The projective has no first extensions with any representation, including an old source.
Thus its universal-extension multiplicity is always zero. -/
theorem vertexProjective_ext_finrank_eq_zero (v : Q) (B : RepSpace k Q W) :
    Module.finrank k (extSpace (vertexProjective (k := k) v) B) = 0 := by
  have := vertexProjective_ext_subsingleton v B
  exact Module.finrank_zero_of_subsingleton

/-- Every coordinate target whose dimension vanishes at `v` is perpendicular to `P_v`. -/
theorem vertexProjective_perp_of_dimension_zero (b : Q → ℕ) (v : Q) (hv : b v = 0)
    (B : CoordRep k Q b) :
    Subsingleton (homSpace (vertexProjective (k := k) v) B) ∧
      Subsingleton (extSpace (vertexProjective (k := k) v) B) := by
  have : Subsingleton (Fin (b v) → k) := by rw [hv]; infer_instance
  exact vertexProjective_perp_of_zero v B

end Quiver.RepSpace.Reduction
