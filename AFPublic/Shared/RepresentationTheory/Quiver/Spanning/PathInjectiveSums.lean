/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexPathInjective
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
public import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic

/-!
# The fixed map between sums of path-dual injectives

## Main declarations

* `pathInjectiveSumHomEquiv`
* `pathInjectiveSum_differential_surjective`
* `pathInjectiveGamma`
* `pathInjectiveGamma_root`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q I J S : Type} [Field k] [Quiver.{0} Q]
variable {W : Q → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- A product of path-dual injectives, used as the two terms of the injective presentation. -/
def pathInjectiveSum (v : I → Q) : RepSpace k Q (fun x ↦ ∀ b, Path x (v b) → k) :=
  piRep fun b ↦ vertexPathInjective (v b)

/-- Hom into a sum of path-dual injectives is a product of root covectors. -/
def pathInjectiveSumHomEquiv (v : I → Q) (A : RepSpace k Q W) :
    homSpace A (pathInjectiveSum v) ≃ₗ[k] ∀ b, W (v b) →ₗ[k] k :=
  (homSpacePiEquiv A (fun b ↦ vertexPathInjective (v b))).trans
    (LinearEquiv.piCongrRight fun b ↦ vertexPathHomEquiv (v b) A)

/-- Root coordinates of the product Hom equivalence. -/
theorem pathInjectiveSumHomEquiv_apply (v : I → Q) (A : RepSpace k Q W)
    (f : homSpace A (pathInjectiveSum v)) (b : I) (z : W (v b)) :
    pathInjectiveSumHomEquiv v A f b z = f.val (v b) z b Path.nil := rfl

/-- The actual Hom differential against a product of path-dual injectives is surjective. -/
theorem pathInjectiveSum_differential_surjective (v : I → Q) (A : RepSpace k Q W) :
    Function.Surjective (homDifferential A (pathInjectiveSum v)) := by
  intro d
  let d' (b : I) : ArrowMaps k Q W (fun x ↦ Path x (v b) → k) :=
    fun x y e ↦ (LinearMap.proj b).comp (d x y e)
  let f (b : I) := (vertexPathCochainSplit (v b) A).symm (0, d' b)
  refine ⟨fun x ↦ LinearMap.pi fun b ↦ f b x, ?_⟩
  funext x y e
  refine LinearMap.ext fun z ↦ ?_
  funext b
  have h := congrArg Prod.snd ((vertexPathCochainSplit (v b) A).apply_symm_apply (0, d' b))
  rw [vertexPathCochainSplit_apply] at h
  exact LinearMap.congr_fun (congrFun (congrFun (congrFun h x) y) e) z

/-- Ext vanishes for these products; no finite-dimensionality argument is needed. -/
theorem pathInjectiveSum_ext_subsingleton (v : I → Q) (A : RepSpace k Q W) :
    Subsingleton (extSpace A (pathInjectiveSum v)) := by
  rw [extSpace, LinearMap.range_eq_top.mpr (pathInjectiveSum_differential_surjective v A)]
  infer_instance

/-- Projection onto an actual injective summand. -/
def pathInjectiveProjection (v : I → Q) (b : I) :
    homSpace (pathInjectiveSum (k := k) v) (vertexPathInjective (v b)) :=
  ⟨fun _ ↦ LinearMap.proj b, by rw [mem_homSpace]; intros; rfl⟩

/-- Inclusion of an actual injective summand. -/
def pathInjectiveInclusion [DecidableEq I] (v : I → Q) (b : I) :
    homSpace (vertexPathInjective (k := k) (v b)) (pathInjectiveSum v) :=
  ⟨fun x ↦ LinearMap.single k (fun a ↦ Path x (v a) → k) b, by
    rw [mem_homSpace]
    intro x y e
    refine LinearMap.ext fun z ↦ ?_
    funext a p
    by_cases h : a = b
    · subst a
      simp [pathInjectiveSum, piRep, vertexPathInjective]
    · simp [pathInjectiveSum, piRep, vertexPathInjective, h]⟩

/-- One path as a reverse map between the prescribed injective sums. -/
def pathInjectiveSummandMap [DecidableEq I] (v : I → Q) (w : J → Q)
    (b : I) (a : J) (p : Path (v b) (w a)) :
    homSpace (pathInjectiveSum (k := k) w) (pathInjectiveSum v) :=
  homComp (pathInjectiveInclusion v b)
    (homComp (pathInjectiveMap p) (pathInjectiveProjection w a))

/-- The fixed map of injectives associated to a matrix of linear combinations of paths. -/
def pathInjectiveGamma [Fintype S] [DecidableEq I]
    (v : I → Q) (w : J → Q) (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k) :
    homSpace (pathInjectiveSum (k := k) w) (pathInjectiveSum v) :=
  ∑ s, c s • pathInjectiveSummandMap (k := k) v w (source s) (target s) (p s)

/-- Root evaluation of a summand is exactly path transport on the selected covector. -/
theorem pathInjectiveSummandMap_root [DecidableEq I]
    (v : I → Q) (w : J → Q) (b : I) (a : J) (p : Path (v b) (w a))
    (A : RepSpace k Q W) (f : homSpace A (pathInjectiveSum w)) :
    pathInjectiveSumHomEquiv v A (homComp (pathInjectiveSummandMap v w b a p) f) =
      Pi.single b ((pathInjectiveSumHomEquiv w A f a).comp (pathAction A p)) := by
  funext t
  refine LinearMap.ext fun z ↦ ?_
  rw [pathInjectiveSumHomEquiv_apply]
  by_cases h : t = b
  · subst t
    simp only [Pi.single_eq_same, LinearMap.comp_apply]
    change (Pi.single (M :=  fun t ↦ Path (v b) (v t) → k) b
      (fun r ↦ f.val (v b) z a (r.comp p))) b Path.nil = _
    rw [Pi.single_eq_same, Path.nil_comp]
    exact vertexPathHomEquiv_path (w a) A
      ((homSpacePiEquiv A (fun a ↦ vertexPathInjective (w a))) f a) p z
  · simp [homComp, pathInjectiveSummandMap, pathInjectiveInclusion,
      h]

/-- Under Hom/root evaluation the fixed injective map is the transpose path operator.
The formula includes every strand coefficient, so it applies to linear combinations of paths. -/
theorem pathInjectiveGamma_root [Fintype S] [DecidableEq I]
    (v : I → Q) (w : J → Q) (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k)
    (A : RepSpace k Q W) (f : homSpace A (pathInjectiveSum w)) :
    pathInjectiveSumHomEquiv v A (homComp (pathInjectiveGamma v w source target p c) f) =
      ∑ s, c s • Pi.single (source s)
        ((pathInjectiveSumHomEquiv w A f (target s)).comp (pathAction A (p s))) := by
  have h : homComp (pathInjectiveGamma v w source target p c) f =
      ∑ s, c s • homComp (pathInjectiveSummandMap v w (source s) (target s) (p s)) f := by
    refine Subtype.ext (funext fun x ↦ LinearMap.ext fun z ↦ ?_)
    simp [homComp, pathInjectiveGamma]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, pathInjectiveSummandMap_root]

end Quiver.RepSpace.Spanning
