/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCochainSplitting
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathFirstInduction

/-!
# Path-dual injectives and evaluation of Hom maps

## Main declarations

* `vertexPathCochainSplit`
* `vertexPathHomEquiv`
* `pathInjectiveMap_hom_root`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {W : Q → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The actual path-dual injective at a vertex, with arrows acting by prepending paths. -/
def vertexPathInjective (v : Q) : RepSpace k Q (fun x ↦ Path x v → k) :=
  fun _ _ e ↦ LinearMap.funLeft k k (fun p ↦ e.toPath.comp p)

/-- Actual vertex Hom cochains are exactly path-indexed covectors. -/
def vertexPathCochainEquiv (v : Q) :
    VertexMaps k Q W (fun x ↦ Path x v → k) ≃ₗ[k] PathVertexCochains (R := k) W v where
  toFun f x p := (LinearMap.proj p).comp (f x)
  invFun f x := LinearMap.pi (f x)
  left_inv f := by funext x; apply LinearMap.ext; intro z; funext p; rfl
  right_inv f := by funext x p; apply LinearMap.ext; intro z; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual arrow Hom cochains are exactly arrow-and-tail-indexed covectors. -/
def arrowPathCochainEquiv (v : Q) :
    ArrowMaps k Q W (fun x ↦ Path x v → k) ≃ₗ[k] PathArrowCochains (R := k) W v where
  toFun f x y e p := (LinearMap.proj p).comp (f x y e)
  invFun f x y e := LinearMap.pi (f x y e)
  left_inv f := by funext x y e; apply LinearMap.ext; intro z; funext p; rfl
  right_inv f := by funext x y e p; apply LinearMap.ext; intro z; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual AF Hom differential has precisely the universal path-covector formula. -/
theorem vertexPathDifferential_equiv (v : Q) (A : RepSpace k Q W)
    (f : VertexMaps k Q W (fun x ↦ Path x v → k)) :
    arrowPathCochainEquiv v (homDifferential A (vertexPathInjective v) f) =
      pathCochainDifferential v A (vertexPathCochainEquiv v f) := rfl

/-- The actual Hom differential against the path-dual injective splits, with root covector first. -/
def vertexPathCochainSplit (v : Q) (A : RepSpace k Q W) :
    VertexMaps k Q W (fun x ↦ Path x v → k) ≃ₗ[k]
      (W v →ₗ[k] k) × ArrowMaps k Q W (fun x ↦ Path x v → k) :=
  (vertexPathCochainEquiv v).trans ((pathCochainSplit v A).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl k _) (arrowPathCochainEquiv v).symm))

/-- The split map's second coordinate is the ACTUAL differential, with the AF sign convention. -/
theorem vertexPathCochainSplit_apply (v : Q) (A : RepSpace k Q W)
    (f : VertexMaps k Q W (fun x ↦ Path x v → k)) :
    vertexPathCochainSplit v A f =
      ((LinearMap.proj Path.nil).comp (f v), homDifferential A (vertexPathInjective v) f) := by
  apply Prod.ext rfl
  exact (arrowPathCochainEquiv v).symm_apply_eq.mpr
    (vertexPathDifferential_equiv v A f).symm

/-- Evaluation at the trivial path is the actual representing equivalence Hom(A,I_v)=A_v dual. -/
def vertexPathHomEquiv (v : Q) (A : RepSpace k Q W) :
    homSpace A (vertexPathInjective v) ≃ₗ[k] (W v →ₗ[k] k) where
  toFun f := (LinearMap.proj Path.nil).comp (f.val v)
  invFun root := ⟨(vertexPathCochainSplit v A).symm (root, 0), by
    change homDifferential A (vertexPathInjective v) _ = 0
    have h := congrArg Prod.snd ((vertexPathCochainSplit v A).apply_symm_apply (root, 0))
    rw [vertexPathCochainSplit_apply] at h
    exact h⟩
  left_inv f := by
    refine Subtype.ext ((vertexPathCochainSplit v A).injective ?_)
    rw [LinearEquiv.apply_symm_apply, vertexPathCochainSplit_apply]
    exact Prod.ext rfl (f.property : homDifferential A (vertexPathInjective v) f.val = 0).symm
  right_inv root := by
    have h := congrArg Prod.fst ((vertexPathCochainSplit v A).apply_symm_apply (root, 0))
    rwa [vertexPathCochainSplit_apply] at h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport along a concatenation has the usual composition order. -/
theorem pathAction_comp (A : RepSpace k Q W) {x y z : Q} (p : Path x y) (q : Path y z) :
    pathAction A (p.comp q) = (pathAction A q).comp (pathAction A p) := by
  induction q with
  | nil => rfl
  | cons q e ih =>
    simp only [Path.comp_cons, pathAction, ih, LinearMap.comp_assoc]

/-- A morphism into the injective is its root covector transported along every actual path. -/
theorem vertexPathHomEquiv_path (v : Q) (A : RepSpace k Q W)
    (f : homSpace A (vertexPathInjective v)) {x : Q} (p : Path x v) (z : W x) :
    f.val x z p = vertexPathHomEquiv v A f (pathAction A p z) := by
  have h : ∀ (x : Q) (p : Path x v), ∀ z : W x,
      f.val x z p = vertexPathHomEquiv v A f (pathAction A p z) := by
    apply path_prepend_induction (C := fun x p ↦ ∀ z : W x,
      f.val x z p = vertexPathHomEquiv v A f (pathAction A p z))
    · exact fun z ↦ rfl
    · intro x y e p ih z
      have hn := congrArg (fun L : W x →ₗ[k] (Path y v → k) ↦ L z p)
        ((mem_homSpace _ _ _).mp f.property x y e)
      have hp : pathAction A (e.toPath.comp p) = (pathAction A p).comp (A x y e) := by
        rw [pathAction_comp]
        rfl
      rw [hp]
      exact hn.trans (ih (A x y e z))
  exact h x p z

/-- A directed path gives the fixed reverse map between its endpoint injectives. -/
def pathInjectiveMap {i j : Q} (p : Path i j) :
    homSpace (vertexPathInjective (k := k) j) (vertexPathInjective i) :=
  ⟨fun x ↦ LinearMap.funLeft k k (fun r : Path x i ↦ r.comp p), by
    rw [mem_homSpace]
    intro x y e
    refine LinearMap.ext fun z ↦ ?_
    funext r
    change z ((e.toPath.comp r).comp p) = z (e.toPath.comp (r.comp p))
    rw [Path.comp_assoc]⟩

/-- Under the actual Hom/root equivalence, the path map acts by composition with A_p. -/
theorem pathInjectiveMap_hom_root (A : RepSpace k Q W) {i j : Q} (p : Path i j)
    (f : homSpace A (vertexPathInjective j)) :
    vertexPathHomEquiv i A (homComp (pathInjectiveMap p) f) =
      (vertexPathHomEquiv j A f).comp (pathAction A p) := by
  refine LinearMap.ext fun z ↦ ?_
  change f.val i z (Path.nil.comp p) = vertexPathHomEquiv j A f (pathAction A p z)
  rw [Path.nil_comp]
  exact vertexPathHomEquiv_path j A f p z

end Quiver.RepSpace.Spanning
