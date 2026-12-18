/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarHomComplex
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathTargets
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCovectorCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCochainKernel
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The universal Hom complex of the actual path injectives

## Main declarations

* `scalarPathDifferential_equiv`
* `scalarPathDifferential_surjective`
* `scalarPathKernelEquiv`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k Q I : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R]
variable (a : Q → ℕ) (v : I → Q) [Finite I] [∀ x b, Finite (Path x (v b))]

/-- Rearrange the actual scalar-extended vertex cochains into path coefficient arrays. -/
def scalarPathArray0 :
    ScalarHomC0 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (v b) → k) ≃ₗ[R]
      (∀ b x, Path x (v b) → Fin (a x) → R) where
  toFun f b x p c := scalarPathCoordinates v x (f x c) b p
  invFun f x c := (scalarPathCoordinates v x).symm (fun b p ↦ f b x p c)
  left_inv f := by
    funext x c
    exact (scalarPathCoordinates v x).injective (LinearEquiv.apply_symm_apply _ _)
  right_inv f := by
    funext b x p c
    exact congrFun (congrFun ((scalarPathCoordinates v x).apply_symm_apply
      (fun b p ↦ f b x p c)) b) p
  map_add' f g := by
    funext b x p c
    exact congrFun (congrFun ((scalarPathCoordinates v x).map_add (f x c) (g x c)) b) p
  map_smul' t f := by
    funext b x p c
    exact congrFun (congrFun ((scalarPathCoordinates v x).map_smul t (f x c)) b) p

/-- Rearrange the actual scalar-extended arrow cochains into path coefficient arrays. -/
def scalarPathArray1 :
    ScalarHomC1 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (v b) → k) ≃ₗ[R]
      (∀ b x y, (x ⟶ y) → Path y (v b) → Fin (a x) → R) where
  toFun f b x y e p c := scalarPathCoordinates v y (f x y e c) b p
  invFun f x y e c := (scalarPathCoordinates v y).symm (fun b p ↦ f b x y e p c)
  left_inv f := by
    funext x y e c
    exact (scalarPathCoordinates v y).injective (LinearEquiv.apply_symm_apply _ _)
  right_inv f := by
    funext b x y e p c
    exact congrFun (congrFun ((scalarPathCoordinates v y).apply_symm_apply
      (fun b p ↦ f b x y e p c)) b) p
  map_add' f g := by
    funext b x y e p c
    exact congrFun (congrFun ((scalarPathCoordinates v y).map_add (f x y e c) (g x y e c)) b) p
  map_smul' t f := by
    funext b x y e p c
    exact congrFun (congrFun ((scalarPathCoordinates v y).map_smul t (f x y e c)) b) p

/-- The vertex cochain coordinates are the actual polynomial path covectors. -/
def scalarPathC0Equiv :
    ScalarHomC0 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (v b) → k) ≃ₗ[R]
      (∀ b, PathVertexCochains (R := R) (fun x ↦ Fin (a x) → R) (v b)) :=
  (scalarPathArray0 a v).trans (LinearEquiv.piCongrRight fun _ ↦
    LinearEquiv.piCongrRight fun x ↦ LinearEquiv.piCongrRight fun _ ↦
      (Pi.basisFun R (Fin (a x))).dualBasis.equivFun.symm)

/-- The arrow cochain coordinates are the corresponding polynomial path covectors. -/
def scalarPathC1Equiv :
    ScalarHomC1 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (v b) → k) ≃ₗ[R]
      (∀ b, PathArrowCochains (R := R) (fun x ↦ Fin (a x) → R) (v b)) :=
  (scalarPathArray1 a v).trans (LinearEquiv.piCongrRight fun _ ↦
    LinearEquiv.piCongrRight fun x ↦ LinearEquiv.piCongrRight fun _ ↦
      LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦
        (Pi.basisFun R (Fin (a x))).dualBasis.equivFun.symm)

/-- The inverse dual coordinate equivalence evaluates to the chosen coordinate on basis vectors. -/
theorem dualCoordinate_symm_single (n : ℕ) (f : Fin n → R) (c : Fin n) :
    (Pi.basisFun R (Fin n)).dualBasis.equivFun.symm f (Pi.single c 1) = f c := by
  have h := congrFun ((Pi.basisFun R (Fin n)).dualBasis.equivFun.apply_symm_apply f) c
  rwa [Module.Basis.dualBasis_equivFun, Pi.basisFun_apply] at h

/-- Evaluation of vertex cochain coordinates on the standard source basis. -/
theorem scalarPathC0Equiv_single (f : ScalarHomC0 (k := k) (R := R) a
    (fun x ↦ ∀ b, Path x (v b) → k)) (b : I) (x : Q) (p : Path x (v b)) (c : Fin (a x)) :
    scalarPathC0Equiv a v f b x p (Pi.single c 1) = scalarPathCoordinates v x (f x c) b p :=
  dualCoordinate_symm_single _ _ _

/-- Evaluation of arrow cochain coordinates on the standard source basis. -/
theorem scalarPathC1Equiv_single (f : ScalarHomC1 (k := k) (R := R) a
    (fun x ↦ ∀ b, Path x (v b) → k)) (b : I) (x y : Q) (e : x ⟶ y)
    (p : Path y (v b)) (c : Fin (a x)) :
    scalarPathC1Equiv a v f b x y e p (Pi.single c 1) =
      scalarPathCoordinates v y (f x y e c) b p := dualCoordinate_symm_single _ _ _

/-- The scalar-extended differential is exactly the universal path differential. -/
theorem scalarPathDifferential_equiv
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (f : ScalarHomC0 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (v b) → k)) (b : I) :
    scalarPathC1Equiv a v (scalarHomDifferential A (pathInjectiveSum v) f) b =
      pathCochainDifferential (v b) (fun i j e ↦ (A i j e).mulVecLin)
        (scalarPathC0Equiv a v f b) := by
  funext x y e p
  refine (Pi.basisFun R (Fin (a x))).ext fun c ↦ ?_
  rw [Pi.basisFun_apply, scalarPathC1Equiv_single]
  change scalarPathCoordinates v y
    ((pathInjectiveSum v x y e).baseChange R (f x c) - ∑ r, A x y e r c • f y r) b p =
      scalarPathC0Equiv a v f b x (e.toPath.comp p) (Pi.single c 1) -
        scalarPathC0Equiv a v f b y p ((A x y e).mulVecLin (Pi.single c 1))
  rw [scalarPathC0Equiv_single, covector_comp_mulVec_coordinate]
  simp_rw [scalarPathC0Equiv_single]
  rw [map_sub, map_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [scalarPathCoordinates_arrow]

/-- Surjectivity of the actual UNIVERSAL scalar-extended Hom differential. -/
theorem scalarPathDifferential_surjective
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R) :
    Function.Surjective (scalarHomDifferential A (pathInjectiveSum (k := k) v)) := by
  intro d
  let F (b : I) : PathVertexCochains (R := R) (fun x ↦ Fin (a x) → R) (v b) :=
    fun _x p ↦ pathCochainFill (v b) (fun i j e ↦ (A i j e).mulVecLin)
    0 (scalarPathC1Equiv a v d b) p
  refine ⟨(scalarPathC0Equiv a v).symm F, (scalarPathC1Equiv a v).injective ?_⟩
  funext b
  rw [scalarPathDifferential_equiv, LinearEquiv.apply_symm_apply]
  exact pathCochainDifferential_fill _ _ _ _

/-- The kernel of the actual scalar-extended Hom differential is represented by root covectors. -/
def scalarPathKernelEquiv
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R) :
    LinearMap.ker (scalarHomDifferential A (pathInjectiveSum (k := k) v)) ≃ₗ[R]
      (∀ b, (Fin (a (v b)) → R) →ₗ[R] R) where
  toFun f b := scalarPathC0Equiv a v f.val b (v b) Path.nil
  invFun root := ⟨(scalarPathC0Equiv a v).symm
    (fun b _x p ↦ pathCochainFill (v b) (fun i j e ↦ (A i j e).mulVecLin) (root b) 0 p), by
      apply (scalarPathC1Equiv a v).injective
      funext b
      rw [scalarPathDifferential_equiv, LinearEquiv.apply_symm_apply, map_zero]
      exact pathCochainDifferential_fill _ _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply (scalarPathC0Equiv a v).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    have hz : pathCochainDifferential (v b) (fun i j e ↦ (A i j e).mulVecLin)
        (scalarPathC0Equiv a v f.val b) = 0 := by
      rw [← scalarPathDifferential_equiv,
        show scalarHomDifferential A _ f.val = 0 from f.property, map_zero]
      rfl
    have h := pathCochainFill_root_differential (v b) (fun i j e ↦ (A i j e).mulVecLin)
      (scalarPathC0Equiv a v f.val b)
    rwa [hz] at h
  right_inv root := by
    funext b
    change scalarPathC0Equiv a v ((scalarPathC0Equiv a v).symm _) b (v b) Path.nil = _
    rw [LinearEquiv.apply_symm_apply]
    exact pathCochainFill_nil _ _ _ _
  map_add' f g := by
    funext b
    exact congrFun (congrFun (congrFun ((scalarPathC0Equiv a v).map_add f.val g.val) b)
      (v b)) Path.nil
  map_smul' t f := by
    funext b
    exact congrFun (congrFun (congrFun ((scalarPathC0Equiv a v).map_smul t f.val) b)
      (v b)) Path.nil

end Quiver.RepSpace.Spanning
