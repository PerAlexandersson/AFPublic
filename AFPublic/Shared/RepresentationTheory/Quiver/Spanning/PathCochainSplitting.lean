/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathFirstInduction
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import TauCeti.RepresentationTheory.Quiver.FirstArrow
public import Mathlib.Algebra.Algebra.Basic

/-!
# Universal polynomial splitting of the injective Hom differential

## Main declarations

* `pathCochainFill`
* `pathCochainSplit`
* `pathCochainDifferential_fill`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {R Q : Type*} [CommRing R] [Quiver Q]
variable (W : Q → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- Vertex cochains against the path-dual at v, written as path-indexed covectors. -/
abbrev PathVertexCochains (v : Q) := ∀ x : Q, Path x v → (W x →ₗ[R] R)

/-- Arrow cochains against the path-dual at v, with the original arrow and tail path. -/
abbrev PathArrowCochains (v : Q) := ∀ x y : Q, (x ⟶ y) → Path y v → (W x →ₗ[R] R)

variable {W} (v : Q) (A : ∀ i j : Q, (i ⟶ j) → (W i →ₗ[R] W j))

/-- The actual Hom differential in path-covector coordinates, over any commutative ring. -/
def pathCochainDifferential :
    PathVertexCochains (R := R) W v →ₗ[R] PathArrowCochains (R := R) W v where
  toFun f x y e p := f x (e.toPath.comp p) - (f y p).comp (A x y e)
  map_add' f g := by
    funext x y e p
    refine LinearMap.ext fun z ↦ ?_
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    abel
  map_smul' c f := by
    funext x y e p
    refine LinearMap.ext fun z ↦ ?_
    simp only [Pi.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, RingHom.id_apply, smul_eq_mul, mul_sub]

/-- Solve the polynomial cochain equation by the actual first-arrow recursion.
No division or field structure is used. -/
def pathCochainFill (root : W v →ₗ[R] R) (d : PathArrowCochains (R := R) W v)
    {x : Q} (p : Path x v) : W x →ₗ[R] R :=
  match _h : TauCeti.pathFirstArrowEquiv x v p with
  | .inl hx => hx.down.symm ▸ root
  | .inr ⟨y, e, q⟩ => d x y e q + (pathCochainFill root d q).comp (A x y e)
termination_by p.length
decreasing_by
  have hp := eq_prepend_of_first p e q _h
  rw [hp, Path.length_comp, Path.length_toPath]
  lia

/-- The solved cochain has the prescribed root covector. -/
theorem pathCochainFill_nil (root : W v →ₗ[R] R) (d : PathArrowCochains (R := R) W v) :
    pathCochainFill v A root d Path.nil = root := by
  rw [pathCochainFill, TauCeti.pathFirstArrowEquiv_nil]

/-- The solved cochain has exactly the prescribed defect at every first arrow. -/
theorem pathCochainFill_prepend (root : W v →ₗ[R] R) (d : PathArrowCochains (R := R) W v)
    {x y : Q} (e : x ⟶ y) (p : Path y v) :
    pathCochainFill v A root d (e.toPath.comp p) =
      d x y e p + (pathCochainFill v A root d p).comp (A x y e) := by
  rw [pathCochainFill, TauCeti.pathFirstArrowEquiv_toPath_comp]

/-- First-arrow recursion recovers every cochain from its root and its Hom differential. -/
theorem pathCochainFill_root_differential (f : PathVertexCochains (R := R) W v) :
    (fun _x p ↦ pathCochainFill v A (f v Path.nil) (pathCochainDifferential v A f) p) = f := by
  funext x p
  apply path_prepend_induction (C := fun x p ↦
    pathCochainFill v A (f v Path.nil) (pathCochainDifferential v A f) p = f x p)
  · exact pathCochainFill_nil v A _ _
  · intro x y e p ih
    rw [pathCochainFill_prepend, ih]
    change (f x (e.toPath.comp p) - (f y p).comp (A x y e)) +
      (f y p).comp (A x y e) = _
    exact sub_add_cancel _ _

/-- The recursive solution has the prescribed entire arrow cochain as differential. -/
theorem pathCochainDifferential_fill (root : W v →ₗ[R] R)
    (d : PathArrowCochains (R := R) W v) :
    pathCochainDifferential v A (fun _x p ↦ pathCochainFill v A root d p) = d := by
  funext x y e p
  change pathCochainFill v A root d (e.toPath.comp p) -
    (pathCochainFill v A root d p).comp (A x y e) = _
  rw [pathCochainFill_prepend, add_sub_cancel_right]

/-- The UNIVERSAL polynomial Hom-differential splitting for a path-dual injective.
It is an isomorphism over every commutative ring, including the universal polynomial ring. -/
def pathCochainSplit : PathVertexCochains (R := R) W v ≃ₗ[R]
    (W v →ₗ[R] R) × PathArrowCochains (R := R) W v where
  toFun f := (f v Path.nil, pathCochainDifferential v A f)
  invFun z := fun _x p ↦ pathCochainFill v A z.1 z.2 p
  left_inv f := pathCochainFill_root_differential v A f
  right_inv z := Prod.ext (pathCochainFill_nil v A z.1 z.2)
    (pathCochainDifferential_fill v A z.1 z.2)
  map_add' f g := Prod.ext rfl (map_add (pathCochainDifferential v A) f g)
  map_smul' c f := Prod.ext rfl (map_smul (pathCochainDifferential v A) c f)

end Quiver.RepSpace.Spanning
