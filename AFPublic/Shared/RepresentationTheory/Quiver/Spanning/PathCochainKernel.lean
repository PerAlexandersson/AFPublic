/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCochainSplitting
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.InjectiveCokernelComparison
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathFirstInduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCovectorCoordinates

/-!
# Universal polynomial path cochain kernels and path maps

## Main declarations

* `pathCochainKernelEquiv`
* `pathCochainMap_comm`
* `pathCochainKernelMap_root`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {R Q : Type*} [CommRing R] [Quiver Q]
variable {W : Q → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- Root evaluation identifies the universal polynomial cochain kernel with the vertex dual. -/
def pathCochainKernelEquiv (v : Q) (A : ∀ i j : Q, (i ⟶ j) → (W i →ₗ[R] W j)) :
    LinearMap.ker (pathCochainDifferential v A) ≃ₗ[R] (W v →ₗ[R] R) where
  toFun f := f.val v Path.nil
  invFun root := ⟨fun _x p ↦ pathCochainFill v A root 0 p,
    pathCochainDifferential_fill v A root 0⟩
  left_inv f := by
    apply Subtype.ext
    have h := pathCochainFill_root_differential v A f.val
    rwa [show pathCochainDifferential v A f.val = 0 from f.property] at h
  right_inv root := pathCochainFill_nil v A root 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precomposition of a universal vertex cochain by a fixed path. -/
def pathVertexCochainMap {i j : Q} (p : Path i j) :
    PathVertexCochains (R := R) W j →ₗ[R] PathVertexCochains (R := R) W i where
  toFun f x q := f x (q.comp p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precomposition of a universal arrow cochain by a fixed path. -/
def pathArrowCochainMap {i j : Q} (p : Path i j) :
    PathArrowCochains (R := R) W j →ₗ[R] PathArrowCochains (R := R) W i where
  toFun f x y e q := f x y e (q.comp p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The fixed path map is a cochain map over every coefficient ring. -/
theorem pathCochainMap_comm (A : ∀ i j : Q, (i ⟶ j) → (W i →ₗ[R] W j))
    {i j : Q} (p : Path i j) :
    (pathArrowCochainMap p).comp (pathCochainDifferential j A) =
      (pathCochainDifferential i A).comp (pathVertexCochainMap p) := by
  ext f x y e q z
  change f x (e.toPath.comp (q.comp p)) z - f y (q.comp p) (A x y e z) =
    f x ((e.toPath.comp q).comp p) z - f y (q.comp p) (A x y e z)
  rw [Path.comp_assoc]

/-- The actual map induced on the polynomial cochain kernels. -/
def pathCochainKernelMap (A : ∀ i j : Q, (i ⟶ j) → (W i →ₗ[R] W j))
    {i j : Q} (p : Path i j) :
    LinearMap.ker (pathCochainDifferential j A) →ₗ[R]
      LinearMap.ker (pathCochainDifferential i A) :=
  differentialKernelMap _ _ (pathVertexCochainMap p) (pathArrowCochainMap p)
    (pathCochainMap_comm A p)

/-- The polynomial split's zero-defect inverse is exactly transport by the universal path matrix. -/
theorem pathCochainFill_zero_matrix (a : Q → ℕ)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (v : Q) (root : (Fin (a v) → R) →ₗ[R] R) {x : Q} (p : Path x v) :
    pathCochainFill v (fun i j e ↦ (A i j e).mulVecLin) root 0 p =
      root.comp (matrixPathValue a A p).mulVecLin := by
  apply path_prepend_induction (C := fun x p ↦
    pathCochainFill v (fun i j e ↦ (A i j e).mulVecLin) root 0 p =
      root.comp (matrixPathValue a A p).mulVecLin)
  · rw [pathCochainFill_nil, matrixPathValue, Matrix.mulVecLin_one, LinearMap.comp_id]
  · intro x y e p ih
    rw [pathCochainFill_prepend, ih]
    have hp : matrixPathValue a A (e.toPath.comp p) = matrixPathValue a A p * A x y e := by
      rw [matrixPathValue_comp]
      simp [Quiver.Hom.toPath, matrixPathValue]
    rw [hp, Matrix.mulVecLin_mul]
    change (0 : (Fin (a x) → R) →ₗ[R] R) +
      (root.comp (matrixPathValue a A p).mulVecLin).comp (A x y e).mulVecLin = _
    rw [zero_add]
    rfl

/-- Universal polynomial version of Hom(A,pathMap)=path-matrix transpose,
before flattening roots. -/
theorem pathCochainKernelMap_root (a : Q → ℕ)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    {i j : Q} (p : Path i j)
    (f : LinearMap.ker (pathCochainDifferential j (fun x y e ↦ (A x y e).mulVecLin))) :
    pathCochainKernelEquiv i _ (pathCochainKernelMap _ p f) =
      (pathCochainKernelEquiv j _ f).comp (matrixPathValue a A p).mulVecLin := by
  have h := pathCochainFill_root_differential j (fun x y e ↦ (A x y e).mulVecLin) f.val
  rw [show pathCochainDifferential j _ f.val = 0 from f.property] at h
  have hp := congrFun (congrFun h i) p
  rw [pathCochainFill_zero_matrix] at hp
  change f.val i (Path.nil.comp p) = _
  rw [Path.nil_comp]
  exact hp.symm

end Quiver.RepSpace.Spanning
