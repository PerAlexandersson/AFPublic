/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomBlockComposition
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAffineSlice
import Mathlib.Tactic

/-! # Polynomial parameters for Hom differentials -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The Hom differential is linear in the pair of arrow families, as an operator. -/
@[expose] def homDifferentialParameters :
    (RepSpace k Q V × RepSpace k Q W) →ₗ[k]
      (VertexMaps k Q V W →ₗ[k] ArrowMaps k Q V W) where
  toFun p := homDifferential p.1 p.2
  map_add' p q := by
    apply LinearMap.ext
    intro f
    funext i j a
    apply LinearMap.ext
    intro x
    change (p.2 i j a (f i x) + q.2 i j a (f i x)) -
      f j (p.1 i j a x + q.1 i j a x) =
        (p.2 i j a (f i x) - f j (p.1 i j a x)) +
          (q.2 i j a (f i x) - f j (q.1 i j a x))
    rw [map_add]
    abel
  map_smul' c p := by
    apply LinearMap.ext
    intro f
    funext i j a
    apply LinearMap.ext
    intro x
    change c • p.2 i j a (f i x) - f j (c • p.1 i j a x) =
      c • (p.2 i j a (f i x) - f j (p.1 i j a x))
    rw [map_smul, smul_sub]

theorem homDifferential_smul_arrows (c : k) (A : RepSpace k Q V) (B : RepSpace k Q W)
    (f : VertexMaps k Q V W) :
    homDifferential (c • A) (c • B) f = c • homDifferential A B f := by
  funext i j a
  apply LinearMap.ext
  intro x
  simp [homDifferential, smul_sub]

end Quiver.RepSpace.Reduction

namespace MvPolynomial

variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- The actual polynomial of a linear map, with one variable per input coordinate. -/
@[expose] def linearCoordinates (L : (I → k) →ₗ[k] (J → k)) : J → MvPolynomial I k :=
  fun j ↦ ∑ i, C (L (Pi.single i 1) j) * X i

theorem eval_linearCoordinates (L : (I → k) →ₗ[k] (J → k)) (x : I → k) (j : J) :
    eval x (linearCoordinates L j) = L x j := by
  have hx : x = ∑ i, x i • Pi.single i (1 : k) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he := congrArg (fun y ↦ L y j) hx
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  simpa only [linearCoordinates, map_sum, map_mul, eval_C, eval_X, mul_comm] using he.symm

end MvPolynomial
